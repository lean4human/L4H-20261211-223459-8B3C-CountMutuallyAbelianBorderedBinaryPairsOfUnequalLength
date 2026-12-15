import Target

open Finset Polynomial

namespace BorderCount

lemma digits {α : Type} (s : Finset α) (d f g : α → ℕ) (b : ℕ)
    (hd : Set.InjOn d ↑s) (hf : ∀ i ∈ s, f i < b) (hg : ∀ i ∈ s, g i < b)
    (h : ∑ i ∈ s, f i * b ^ d i = ∑ i ∈ s, g i * b ^ d i) :
    ∀ i ∈ s, f i = g i := by
  classical
  by_contra! bad
  let t := s.filter (fun i => f i ≠ g i)
  have ht : t.Nonempty := by obtain ⟨i, hi, hne⟩ := bad; exact ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image t d ht
  have ⟨has, hne⟩ := mem_filter.mp ha
  have hb : 0 < b := Nat.zero_lt_of_lt (hf a has)
  have dv : (↑(b ^ (d a + 1)) : ℤ) ∣
      ∑ i ∈ s.erase a, ((f i : ℤ) - g i) * (b : ℤ) ^ d i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hia, his⟩ := mem_erase.mp hi
    by_cases he : f i = g i
    · simp [he]
    have hlt : d a < d i := lt_of_le_of_ne (hmin i (mem_filter.mpr ⟨his, he⟩))
      (fun e => hia (hd his has e.symm))
    push_cast
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hlt) _
  have hz : ∑ i ∈ s, ((f i : ℤ) - g i) * (b : ℤ) ^ d i = 0 := by
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h
  rw [← add_sum_erase _ _ has] at hz
  rw [show ∑ i ∈ s.erase a, ((f i : ℤ) - g i) * (b : ℤ) ^ d i = -(((f a : ℤ) - g a) * (b : ℤ) ^ d a) by exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)] at dv
  have small : (b : ℤ) ∣ (f a : ℤ) - g a := by
    push_cast at dv
    rw [pow_succ, mul_comm ((f a : ℤ) - g a), ← mul_neg] at dv
    exact dvd_neg.mp ((mul_dvd_mul_iff_left (show (b : ℤ) ^ d a ≠ 0 by positivity)).mp dv)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs small (by
    have := hf a has
    have := hg a has
    omega)
  omega
end BorderCount

open Finset Polynomial
namespace BorderCount
noncomputable section
open scoped Classical

def score {n : ℕ} (w : ℕ → ℕ) (x : Fin n → Bool) :=
  ∑ i, if x i then w i else 0

lemma expandWords (n : ℕ) (w : ℕ → ℕ) :
    ∏ i ∈ range n, (1 + (X : ℤ[X]) ^ w i) =
      ∑ x : Fin n → Bool, (X : ℤ[X]) ^ score w x := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + (X : ℤ[X]) ^ w i) n]
  have e := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => (X : ℤ[X]) ^ (if b then w i else 0))
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, pow_zero,
    add_comm, score, ← prod_pow_eq_pow_sum] using e

lemma ie (L : Finset ℕ) (P : ℕ → Prop) :
    (∑ s ∈ L.powerset.erase ∅, if ∀ i ∈ s, P i then (-1 : ℤ)^s.card else 0) =
      if ∃ i ∈ L, P i then -1 else 0 := by
  have ee : (L.powerset.filter fun s => ∀ i ∈ s, P i) = (L.filter P).powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_iff]
    grind
  have e := Finset.sum_powerset_neg_one_pow_card (x := L.filter P)
  rw [← ee, sum_filter, ← add_sum_erase _ _ (show ∅ ∈ L.powerset by simp)] at e
  have h : L.filter P = ∅ ↔ ¬ ∃ i ∈ L, P i := by simp [filter_eq_empty_iff]
  simp only [notMem_empty, false_implies, implies_true, ite_true, card_empty, pow_zero, h] at e
  split_ifs at * <;> omega

lemma coeffPair (m n : ℕ) (w v : ℕ → ℕ) (e : ℕ) :
    ((∏ i ∈ range m, (1 + (X : ℤ[X]) ^ w i)) *
      ∏ j ∈ range n, (1 + (X : ℤ[X]) ^ v j)).coeff e =
    ∑ p : (Fin m → Bool) × (Fin n → Bool),
      if score w p.1 + score v p.2 = e then (1 : ℤ) else 0 := by
  rw [expandWords, expandWords, Fintype.sum_prod_type]
  simp only [sum_mul, mul_sum, ← pow_add, Polynomial.finsetSum_coeff, coeff_X_pow, eq_comm]
  exact Finset.sum_comm
end
end BorderCount

open Finset Polynomial
namespace BorderCount

lemma takeSum {n : ℕ} (x : Fin n → Bool) (r : ℕ) (c : Bool) :
    ((List.ofFn x).take r).count c =
    ∑ i, if x i = c ∧ i.val < r then 1 else 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases r with
    | zero => simp
    | succ r =>
      rw [List.take_succ_cons, List.count_cons, ih]
      simp [add_comm]

lemma dropSum {n : ℕ} (x : Fin n → Bool) (r : ℕ) (c : Bool) :
    ((List.ofFn x).drop r).count c =
    ∑ i, if x i = c ∧ r ≤ i.val then 1 else 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases r with
    | zero =>
      have h := ih (fun i => x i.succ) 0
      simp only [List.drop_zero, Nat.zero_le, and_true] at h
      rw [List.drop_zero, List.count_cons, h]
      simp [add_comm]
    | succ r =>
      rw [List.drop_succ_cons, ih]
      simp

lemma boolCount (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp <;> omega

lemma countMatch (l v : List Bool) (r : ℕ) (hl : l.length = r) (hv : v.length = r) :
    (∀ c, l.count c = v.count c) ↔ l.count true + v.count false = r := by
  have := boolCount l
  have := boolCount v
  constructor
  · intro h
    specialize h true
    omega
  · intro h c
    cases c <;> omega

lemma sumWeight {n : ℕ} (x : Fin n → Bool) (c : Bool)
    (s : Finset ℕ) (p : ℕ → ℕ → Prop) [DecidableRel p] (w : ℕ → ℕ) :
    (∑ i, if x i = c then ∑ r ∈ s, if p r i.val then w r else 0 else 0) =
    ∑ r ∈ s, (∑ i, if x i = c ∧ p r i.val then 1 else 0) * w r := by
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = c <;> simp [h]
end BorderCount

open Finset Polynomial
namespace BorderCount
lemma doubleDigits (s t : Finset ℕ) (a b : ℕ → ℕ) (l : ℕ)
    (hs : ∀ i ∈ s, i < l) (ht : ∀ i ∈ t, i < l)
    (ha : ∀ i ∈ s, a i ≤ 2*l) (hb : ∀ i ∈ t, b i ≤ 2*l) :
    ((∑ i ∈ s, a i * (2*l+1)^i) + (∑ i ∈ t, b i * (2*l+1)^(l+i)) =
     (∑ i ∈ s, i * (2*l+1)^i) + (∑ i ∈ t, i * (2*l+1)^(l+i))) ↔
    (∀ i ∈ s, a i = i) ∧ (∀ i ∈ t, b i = i) := by
  constructor
  · intro h
    have e := digits (s.disjSum t) (Sum.elim id (l + ·)) (Sum.elim a b)
      (Sum.elim id id) (2*l+1)
    have h' := e (by
      intro i hi j hj he
      cases i <;> cases j <;> simp_all only [mem_coe, inl_mem_disjSum, inr_mem_disjSum,
        Sum.elim_inl, Sum.elim_inr, id_eq, Sum.inr.injEq] <;> grind)
      (by intro i hi; cases i <;> simp_all only [inl_mem_disjSum, inr_mem_disjSum,
        Sum.elim_inl, Sum.elim_inr] <;> grind)
      (by intro i hi; cases i <;> simp_all only [inl_mem_disjSum, inr_mem_disjSum,
        Sum.elim_inl, Sum.elim_inr, id_eq] <;> grind)
      (by simpa [sum_disjSum] using h)
    exact ⟨fun i hi => h' (.inl i) (by simpa), fun i hi => h' (.inr i) (by simpa)⟩
  · rintro ⟨h,k⟩
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [h i hi])
      (sum_congr rfl fun i hi => by rw [k i hi])

def weight (s t : Finset ℕ) (l : ℕ) (p q : ℕ → ℕ → Prop)
    [DecidableRel p] [DecidableRel q] (i : ℕ) :=
  (∑ r ∈ s, if p r i then (2*l+1)^r else 0) +
  (∑ r ∈ t, if q r i then (2*l+1)^(l+r) else 0)

lemma scoreEq {n : ℕ} (x : Fin n → Bool) (c : Bool) (s t : Finset ℕ) (l : ℕ)
    (p q : ℕ → ℕ → Prop) [DecidableRel p] [DecidableRel q] :
    score (weight s t l p q) (fun i => decide (x i = c)) =
    (∑ r ∈ s, (∑ i, if x i = c ∧ p r i.val then 1 else 0) * (2*l+1)^r) +
    (∑ r ∈ t, (∑ i, if x i = c ∧ q r i.val then 1 else 0) * (2*l+1)^(l+r)) := by
  simp only [score, weight, decide_eq_true_eq, ite_add_zero, sum_add_distrib]
  exact congrArg₂ (· + ·) (sumWeight x c s p fun r => (2*l+1)^r)
    (sumWeight x c t q fun r => (2*l+1)^(l+r))
end BorderCount

open Finset Polynomial
namespace BorderCount
abbrev pref (r i : ℕ) := i < r
abbrev suff (n r i : ℕ) := n-r ≤ i


def border (m : ℕ) (x y : List Bool) (r : ℕ) :=
  ∀ c : Bool, (x.drop (m-r)).count c = (y.take r).count c
def code (s t : Finset ℕ) (l : ℕ) :=
  (∑ r ∈ s, r*(2*l+1)^r) + (∑ r ∈ t, r*(2*l+1)^(l+r))

lemma decode {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool)
    (s t : Finset ℕ) (l : ℕ) (hl : l = min m n)
    (hs : ∀ r ∈ s, r < l) (ht : ∀ r ∈ t, r < l) :
    score (weight s t l (suff m) pref) x +
    score (weight s t l pref (suff n)) (fun i => !(y i)) = code s t l ↔
    (∀ r ∈ s, border m (List.ofFn x) (List.ofFn y) r) ∧
    (∀ r ∈ t, border n (List.ofFn y) (List.ofFn x) r) := by
  have hx := scoreEq x true s t l (suff m) pref
  have hy := scoreEq y false s t l pref (suff n)
  have ex : (fun i => decide (x i = true)) = x := by funext i; cases x i <;> rfl
  have ey : (fun i => decide (y i = false)) = (fun i => !(y i)) := by funext i; cases y i <;> rfl
  rw [ex] at hx
  rw [ey] at hy
  rw [hx, hy, add_add_add_comm]
  simp only [pref, suff, ← takeSum x _ true, ← dropSum x _ true, ← takeSum y _ false, ← dropSum y _ false, ← sum_add_distrib, ← add_mul, code]
  let u := List.ofFn x
  let v := List.ofFn y
  have hu : u.length = m := List.length_ofFn
  have hv : v.length = n := List.length_ofFn
  have lens (r : ℕ) (h : r < l) :
      (u.drop (m-r)).length = r ∧ (v.take r).length = r ∧
      (u.take r).length = r ∧ (v.drop (n-r)).length = r := by
    simp only [List.length_drop, List.length_take, hu, hv]
    omega
  rw [doubleDigits s t _ _ l hs ht]
  · apply and_congr
    · apply forall_congr'; intro r; apply forall_congr'; intro hr
      have h := lens r (hs r hr)
      exact (countMatch _ _ r h.1 h.2.1).symm
    · apply forall_congr'; intro r; apply forall_congr'; intro hr
      have h := lens r (ht r hr)
      rw [← countMatch _ _ r h.2.2.1 h.2.2.2]
      exact forall_congr' fun _ => eq_comm
  · intro i hi
    have h := hs i hi
    have e := lens i h
    have a := boolCount (u.drop (m-i))
    have b := boolCount (v.take i)
    dsimp [u,v] at *
    omega
  · intro i hi
    have h := ht i hi
    have e := lens i h
    have a := boolCount (u.take i)
    have b := boolCount (v.drop (n-i))
    dsimp [u,v] at *
    omega
end BorderCount

open Finset Polynomial
namespace BorderCount
open scoped Classical
noncomputable section

lemma countBoth {α : Type} [Fintype α] (L : Finset ℕ) (P Q : α → ℕ → Prop)
    (I : Finset ℕ → Finset ℕ → ℤ)
    (h : ∀ s ∈ L.powerset.erase ∅, ∀ t ∈ L.powerset.erase ∅,
      I s t = ∑ x, if (∀ r ∈ s, P x r) ∧ (∀ r ∈ t, Q x r) then (1:ℤ) else 0) :
    (Set.ncard {x | (∃ r ∈ L, P x r) ∧ (∃ r ∈ L, Q x r)} : ℤ) =
      ∑ s ∈ L.powerset.erase ∅, ∑ t ∈ L.powerset.erase ∅,
        (-1:ℤ)^(s.card+t.card) * I s t := by
  let A := L.powerset.erase ∅
  let F (R : α → ℕ → Prop) (x : α) (s : Finset ℕ) :=
    if ∀ i ∈ s, R x i then (-1:ℤ)^s.card else 0
  have card : (Set.ncard {x | (∃ r ∈ L, P x r) ∧ (∃ r ∈ L, Q x r)} : ℤ) =
      ∑ x, if (∃ r ∈ L, P x r) ∧ (∃ r ∈ L, Q x r) then (1:ℤ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
    congr 2
    ext
    simp
  rw [card]
  trans ∑ x, (∑ s ∈ A, F P x s) * (∑ t ∈ A, F Q x t)
  · apply sum_congr rfl
    intro x _
    unfold F A
    rw [ie, ie]
    split_ifs <;> simp_all only [neg_mul_neg, one_mul, zero_mul, mul_zero] <;> tauto
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [h s hs t ht, mul_sum, pow_add]
  apply sum_congr rfl
  intro x _
  simp only [F, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, ite_and]
  split_ifs <;> rfl

def flipY (m n : ℕ) : Equiv.Perm ((Fin m → Bool) × (Fin n → Bool)) where
  toFun p := (p.1, fun i => !(p.2 i))
  invFun p := (p.1, fun i => !(p.2 i))
  left_inv p := by simp
  right_inv p := by simp
end
end BorderCount

open BorderCount


theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m n _
  dsimp only
  have rev (p : (Fin m → Bool) × (Fin n → Bool)) (r : ℕ) :
      (∀ c : Bool, ((List.ofFn p.1).take r).count c = ((List.ofFn p.2).drop (n-r)).count c) ↔
        border n (List.ofFn p.2) (List.ofFn p.1) r := forall_congr' fun _ => eq_comm
  simp only [rev]
  apply countBoth ((range (min m n)).erase 0)
    (fun p : (Fin m → Bool) × (Fin n → Bool) =>
      border m (List.ofFn p.1) (List.ofFn p.2))
    (fun p => border n (List.ofFn p.2) (List.ofFn p.1))
  intro s hs t ht
  rw [coeffPair, ← Equiv.sum_comp (flipY m n)]
  apply sum_congr rfl
  intro p _
  have bound (a : Finset ℕ) (ha : a ∈ ((range (min m n)).erase 0).powerset.erase ∅) :
      ∀ i ∈ a, i < min m n := fun i hi =>
    mem_range.mp (mem_of_mem_erase (mem_powerset.mp (mem_of_mem_erase ha) hi))
  exact if_congr (decode p.1 p.2 s t _ rfl (bound s hs) (bound t ht)) rfl rfl

import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), m ≠ n →
    let limit := min m n
    let lengths := (Finset.range limit).erase 0
    let hasBorders : ((Fin m → Bool) × (Fin n → Bool)) → Prop := fun pair =>
      let u := List.ofFn pair.1
      let v := List.ofFn pair.2
      (∃ r ∈ lengths, ∀ c : Bool, (u.drop (m - r)).count c = (v.take r).count c) ∧
      (∃ r ∈ lengths, ∀ c : Bool, (u.take r).count c = (v.drop (n - r)).count c)
    let base := 2 * limit + 1
    let choices := lengths.powerset.erase ∅
    let intersectionCount : Finset ℕ → Finset ℕ → ℤ := fun s t =>
      let exponent :=
        Finset.sum s (fun r => r * base ^ r) +
        Finset.sum t (fun r => r * base ^ (limit + r))
      let weightU : ℕ → ℕ := fun i =>
        Finset.sum s (fun r => if m - r ≤ i then base ^ r else 0) +
        Finset.sum t (fun r => if i < r then base ^ (limit + r) else 0)
      let weightV : ℕ → ℕ := fun j =>
        Finset.sum s (fun r => if j < r then base ^ r else 0) +
        Finset.sum t (fun r => if n - r ≤ j then base ^ (limit + r) else 0)
      let product :=
        Finset.prod (Finset.range m) (fun i => 1 + (Polynomial.X : Polynomial ℤ) ^ (weightU i)) *
        Finset.prod (Finset.range n) (fun j => 1 + (Polynomial.X : Polynomial ℤ) ^ (weightV j))
      product.coeff exponent
    (Set.ncard {pair | hasBorders pair} : ℤ) =
      Finset.sum choices (fun s =>
        Finset.sum choices (fun t =>
          (-1 : ℤ) ^ (s.card + t.card) * intersectionCount s t))

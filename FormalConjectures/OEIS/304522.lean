/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Sum of a Fibonacci number and a positive odd squarefree number

The sequence $a(n)$ counts the number of ordered ways to write $n$ as the sum of a Fibonacci number
(including $F_0 = 0$, with duplicate values $F_1 = F_2 = 1$ counted once) and a positive odd
squarefree number.

*References:*
- [A304522](https://oeis.org/A304522), Zhi-Wei Sun, May 13 2018.
-/

@[expose] public section

namespace OeisA304522

/-- The number of ordered ways to write $n$ as the sum of a Fibonacci number and a positive odd
squarefree number. -/
def a (n : ℕ) : ℕ :=
  (((Finset.range (n + 2)).image Nat.fib).filter fun f =>
    f < n ∧ Odd (n - f) ∧ Squarefree (n - f)).card

/-- The computable definition `a n` equals the cardinality of the set of ordered pairs `(f, s)`
with `f` a Fibonacci number, `s` a positive odd squarefree number, and `f + s = n`. -/
@[category API, AMS 11]
lemma a_eq_ncard (n : ℕ) :
    a n = {p : ℕ × ℕ | (∃ k, Nat.fib k = p.1) ∧ 0 < p.2 ∧ Odd p.2 ∧ Squarefree p.2 ∧
      p.1 + p.2 = n}.ncard := by
  classical
  have hfib : ∀ k : ℕ, k - 1 ≤ Nat.fib k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp
      | 1 => simp
      | 2 => decide
      | 3 => decide
      | m + 4 =>
        have h1 : m + 1 ≤ Nat.fib (m + 2) := ih (m + 2) (by omega)
        have h2 : m + 2 ≤ Nat.fib (m + 3) := ih (m + 3) (by omega)
        have hstep : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
        omega
  let F : Finset ℕ := ((Finset.range (n + 2)).image Nat.fib).filter fun f =>
    f < n ∧ Odd (n - f) ∧ Squarefree (n - f)
  change F.card = _
  rw [← Finset.card_image_of_injective F (f := fun f => (f, n - f))
    (fun _ _ h => (Prod.mk.inj h).1)]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨f, s⟩
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Set.mem_ofPred_eq, F]
  constructor
  · rintro ⟨f', ⟨⟨k, -, rfl⟩, hlt, hodd, hsq⟩, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨⟨k, rfl⟩, by omega, hodd, hsq, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hs, hodd, hsq, hsum⟩
    refine ⟨Nat.fib k, ⟨⟨k, ?_, rfl⟩, by omega, ?_, ?_⟩, ?_⟩
    · have hk := hfib k
      omega
    · rwa [show n - Nat.fib k = s by omega]
    · rwa [show n - Nat.fib k = s by omega]
    · exact Prod.ext rfl (by omega)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 2 := by decide +kernel

/--
"Conjecture: a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 2, 27, 83, 31509."
- Zhi-Wei Sun, May 13 2018.

This theorem states the first part: every positive integer can be written as the sum of a
Fibonacci number and a positive odd squarefree number.
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 0 < n) : 0 < a n := by
  sorry

/--
"Conjecture: a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 2, 27, 83, 31509."
- Zhi-Wei Sun, May 13 2018.

This theorem states the second part: $a(n) = 1$ if and only if
$n \in \{1, 2, 27, 83, 31509\}$.
-/
@[category research open, AMS 11]
theorem conjecture_2 (n : ℕ) : a n = 1 ↔ n ∈ ({1, 2, 27, 83, 31509} : Finset ℕ) := by
  sorry

end OeisA304522

/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Equational677Not255 Contributors.
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License").
You may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/-!
# Equation 677 does not imply equation 255

The magma on `Nat` uses a pairing function whose values exceed both inputs.
Recursion on the second argument determines when a product decodes a pair.
-/

@[expose] public section

namespace EquationalTheories_677_255

/-- A magma equips a type with a binary operation. -/
class Magma (α : Type) where
  op : α → α → α

infix:65 " ◇ " => Magma.op

/-- Equation 255 equates each element with the left-associated product of four copies of itself. -/
abbrev Equation255 (G : Type) [Magma G] := ∀ x : G, x = ((x ◇ x) ◇ x) ◇ x

/-- Equation 677 requires `y ◇ (x ◇ ((y ◇ x) ◇ y))` to equal `x` for every `x` and `y`. -/
abbrev Equation677 (G : Type) [Magma G] := ∀ x y : G, x = y ◇ (x ◇ ((y ◇ x) ◇ y))

/-- An infinite magma satisfies equation 677 and fails equation 255. The implication for
finite magmas is the Equational Theories Project's open Problem 8.1. -/
theorem Equation677_not_implies_Equation255 :
    ∃ (G : Type) (_ : Magma G), Equation677 G ∧ ¬ Equation255 G := by
  have pairing :
      ∃ p : Nat → Nat → Nat,
        (∀ a b : Nat, a < p a b ∧ b < p a b) ∧
        (∀ a b c d : Nat, p a b = p c d → a = c ∧ b = d) := by
    have square (n : Nat) : (n + 1) * (n + 1) = n * n + n + n + 1 := by
      have h : (n + 1) * (n + 1) = n * n + n + (n + 1) := by
        rw [Nat.add_mul n 1 (n + 1), Nat.mul_add n n 1,
          Nat.mul_one n, Nat.one_mul (n + 1)]
      exact Eq.trans h (by omega)
    have separate (a b c d : Nat) (h : a + b < c + d) :
        (a + b) * (a + b) + (a + b) + a + 1 <
        (c + d) * (c + d) + (c + d) + c + 1 := by
      have hle : a + b + 1 ≤ c + d := by omega
      have hs := Nat.mul_le_mul hle hle
      rw [square (a + b)] at hs
      omega
    refine ⟨fun a b => (a + b) * (a + b) + (a + b) + a + 1, ?_, ?_⟩
    · intro a b
      have ha : a < (a + b) * (a + b) + (a + b) + a + 1 := by omega
      have hb : b < (a + b) * (a + b) + (a + b) + a + 1 := by omega
      exact ⟨ha, hb⟩
    · intro a b c d h
      have h₁ : ¬ a + b < c + d :=
        fun hl => Nat.ne_of_lt (separate a b c d hl) h
      have h₂ : ¬ c + d < a + b :=
        fun hl => Nat.ne_of_lt (separate c d a b hl) (Eq.symm h)
      have hs : a + b = c + d := by omega
      have he : (a + b) * (a + b) + (a + b) + a + 1 =
          (c + d) * (c + d) + (c + d) + c + 1 := h
      rw [hs] at he
      exact ⟨by omega, by omega⟩
  match pairing with
  | ⟨p, grow, pair_inj⟩ =>
    have operation :
        ∃ f : Nat → Nat → Nat,
          (∀ a b c : Nat, f a b = c →
            (a < c ∧ b < c ∧ c = p a b) ∨
            (a < b ∧ c < b ∧ b = p c (f (f a c) a))) ∧
          (∀ a t : Nat, a < p t (f (f a t) a) → f a (p t (f (f a t) a)) = t) := by
      have pick (Q : Nat → Prop) (d : Nat) :
          ∃ c, Q c ∨ (c = d ∧ ∀ t, ¬ Q t) := by
        match Classical.em (∃ t, Q t) with
        | Or.inl ⟨t, ht⟩ => exact ⟨t, Or.inl ht⟩
        | Or.inr hn => exact ⟨d, Or.inr ⟨rfl, fun t ht => hn ⟨t, ht⟩⟩⟩
      -- Row `b` can use rows `t` and `a` when both indices are smaller than `b`.
      let step (b : Nat) (prev : (j : Nat) → j < b → Nat → Nat) (a : Nat) : Nat :=
        Classical.choose (pick
          (fun t => ∃ (ht : t < b) (ha : a < b), b = p t (prev a ha (prev t ht a)))
          (p a b))
      let rows : Nat → Nat → Nat :=
        WellFounded.fix (C := fun _ : Nat => Nat → Nat) Nat.lt_wfRel.wf step
      let f (a b : Nat) : Nat := rows b a
      let hit (a b t : Nat) : Prop :=
        ∃ (_ : t < b) (_ : a < b), b = p t (f (f a t) a)
      have entry (a b c : Nat) (hc : f a b = c) :
          hit a b c ∨ (c = p a b ∧ ∀ t, ¬ hit a b t) := by
        have he : f a b = Classical.choose (pick (hit a b) (p a b)) :=
          congrFun (WellFounded.fix_eq (C := fun _ : Nat => Nat → Nat)
            Nat.lt_wfRel.wf step b) a
        rw [Eq.trans (Eq.symm hc) he]
        exact Classical.choose_spec (pick (hit a b) (p a b))
      refine ⟨f, ?_, ?_⟩
      · intro a b c hc
        match entry a b c hc with
        | Or.inl ⟨ht, ha, he⟩ => exact Or.inr ⟨ha, ht, he⟩
        | Or.inr ⟨hp, _⟩ =>
          have hg := grow a b
          rw [← hp] at hg
          exact Or.inl ⟨hg.1, hg.2, hp⟩
      · intro a t ha
        have ht : hit a (p t (f (f a t) a)) t :=
          ⟨(grow t (f (f a t) a)).1, ha, rfl⟩
        match entry a (p t (f (f a t) a)) _ rfl with
        | Or.inl ⟨_, _, he⟩ => exact Eq.symm (pair_inj _ _ _ _ he).1
        | Or.inr ⟨_, hn⟩ => cases (hn t ht)
    match operation with
    | ⟨f, shape, decode_pair⟩ =>
      have bound (a b c : Nat) (hc : f a b = c) : a < b ∨ a < c :=
        Or.elim (shape a b c hc) (fun h => Or.inr h.1) (fun h => Or.inl h.1)
      have larger (a b c : Nat) (hc : f a b = c) (hlt : b < c) : c = p a b := by
        match shape a b c hc with
        | Or.inl h => exact h.2.2
        | Or.inr ⟨_, hcb, _⟩ => omega
      have smaller (a b c : Nat) (hc : f a b = c) (hlt : c < b) :
          b = p c (f (f a c) a) := by
        match shape a b c hc with
        | Or.inl ⟨_, hbc, _⟩ => omega
        | Or.inr h => exact h.2.2
      have inner_pair (x y z w v : Nat) (hz : f y x = z) (hw : f z y = w)
          (hv : f x w = v) : v = p x w := by
        match shape x w v hv with
        | Or.inl h => exact h.2.2
        | Or.inr ⟨hxw, _, hp⟩ =>
          have hy := bound y x z hz
          have hz' := bound z y w hw
          have hw' := larger z y w hw (by omega)
          have eqs := pair_inj _ _ _ _ (Eq.trans (Eq.symm hp) hw')
          have hcycle := eqs.2
          rw [eqs.1] at hcycle
          have hx := bound x z (f x z) rfl
          have ht := bound (f x z) x y hcycle
          have hxz : x < z := by omega
          have hyz : y < z := by omega
          have htz : f x z < z := by omega
          have h₁ := larger y x z hz hxz
          have h₂ := smaller x z (f x z) rfl htz
          have hty := (pair_inj _ _ _ _ (Eq.trans (Eq.symm h₂) h₁)).1
          rw [hty, hz] at hcycle
          cases (Nat.ne_of_lt hyz (Eq.symm hcycle))
      refine ⟨Nat, ⟨f⟩, ?_, ?_⟩
      · intro x y
        have hp := inner_pair x y (f y x) (f (f y x) y) (f x (f (f y x) y)) rfl rfl rfl
        have hy := bound y x (f y x) rfl
        have hz := bound (f y x) y (f (f y x) y) rfl
        have hx := (grow x (f (f y x) y)).1
        have hw := (grow x (f (f y x) y)).2
        have hd := decode_pair y x (by omega)
        exact Eq.symm (Eq.trans (congrArg (f y) hp) hd)
      · intro h
        have hc : f (f (f 0 0) 0) 0 = 0 := Eq.symm (h 0)
        match shape (f (f 0 0) 0) 0 0 hc with
        | Or.inl ⟨_, hlt, _⟩ => exact (Nat.lt_irrefl 0) hlt
        | Or.inr ⟨_, hlt, _⟩ => exact (Nat.lt_irrefl 0) hlt

end EquationalTheories_677_255

module

public import Proofs.Finset.FinsetOptionSumDefs2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

def aux_sym_5163 (L : Type) [DecidableEq L] : Finset (aux_sym_7379 L) := {.o, .z}

theorem aux_mem_lem_321 {L : Type} [DecidableEq L] : aux_sym_7379.o ∈ aux_sym_5163 L := by
  simp [aux_sym_5163]

theorem AuxNs3734.aux_le_lem_9664 (H : AuxNs3734) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ aux_sym_9435 fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v :=
  (dist_eq_lem_47 hh).symm.le.trans
    (dist_le_lem_380 (fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) ⟨.o, aux_mem_lem_321⟩ ⟨.z, by simp [aux_sym_5163]⟩)

theorem AuxNs3734.le_of_norm_lem_13 (H : AuxNs3734) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    aux_sym_9435 (H.aux_sym_195 h s) ≤ s + Real.pi * R :=
  le_of_norm_lem_10 _ (hh.trans hs) hR fun v => by
    cases v with
    | o => exact .inl (by simpa [AuxNs3734.aux_sym_195] using hR)
    | z => exact .inr ⟨h, ⟨hh, hs⟩, rfl⟩
    | t => exact .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩
    | aux_sym_8526 l => exact .inl (hd l)

namespace aux_sym_10453
variable {H : AuxNs3734} {K : Type} [Fintype K] {A B C : aux_sym_10453 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : aux_sym_10453 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.auxDef_12847 h s).ex F G

theorem AuxNs451.aux_lem_7908 (hr : A.AuxNs451 B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  aux_sym_10314.aux_sym_7606.aux_lem_7908 F (hr.aux_sym_4418 h s) hG

open Classical in
@[reducible] def aux_sym_23 (A : aux_sym_10453 H K) (p : A.O → A.Z → Prop) : aux_sym_10453 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem aux_le_lem_3406 (A : aux_sym_10453 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.aux_sym_23 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, aux_sym_7379.aux_sym_425 A.O A.Z K H.X v → ℕ :=
    @aux_sym_7379.rec _ (fun v => aux_sym_7379.aux_sym_425 A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, aux_sym_7379.aux_sym_425 A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, aux_sym_7379.sum_eq]
  have hd := sum_eq_lem_850 (A.auxDef_12847 h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.auxDef_12847 h s).T x else 0) =
      ((A.aux_sym_23 fun a b => α a + β b = e).auxDef_12847 h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact aux_sym_10314.AuxNs6552.aux_lem_7908 F hd hG

def aux_sym_5829 (A B : aux_sym_10453 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).auxDef_12847 h s).X v → Bool :=
  aux_sym_7379.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem aux_lem_14896 (A B : aux_sym_10453 H K) (h s : ℝ) : ((A ⊞ B).auxDef_12847 h s).finsetDef_282 (aux_sym_5163 H.L) (aux_sym_5829 A B h s) := by
  intro x hx u hu v aux_sym_6589
  obtain ⟨a, b, k, y, rfl⟩ := aux_sym_7379.aux_lem_25038 x
  simp only [aux_sym_5163, mem_insert, mem_singleton] at hu aux_sym_6589
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases aux_sym_6589 with rfl | rfl <;> rfl

omit [Fintype K] in
theorem aux_eq_lem_9149 (A B : aux_sym_10453 H K) : A.AuxNs451 ((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = true) :=
  AuxNs451.aux_lem_8390 Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem aux_eq_lem_6881 (A B : aux_sym_10453 H K) : B.AuxNs451 ((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = false) :=
  AuxNs451.aux_lem_8390 Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem aux_eq_lem_6778 (A B : aux_sym_10453 H K) : ((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = true).AuxNs451 A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem aux_eq_lem_4546 (A B : aux_sym_10453 H K) : ((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = false).AuxNs451 B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

theorem aux_le_lem_6428 (A B : aux_sym_10453 H K) (hG : 0 < G) (hV : aux_sym_9435 (H.aux_sym_195 h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := aux_sym_10314.aux_lem_12981 F ((A ⊞ B).auxDef_12847 h s)
    (fun i => (((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = i).auxDef_12847 h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).aux_sym_23 fun a _ => a.isLeft = i).auxDef_12847 h s).T = ((A ⊞ B).auxDef_12847 h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (AuxNs451.aux_lem_7908 F (aux_eq_lem_6778 A B) hG) (AuxNs451.aux_lem_7908 F (aux_eq_lem_4546 A B) hG))

theorem aux_le_lem_2339 (A B : aux_sym_10453 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := aux_sym_10314.sum_le_of_finset_lem_109 F ((A ⊞ B).auxDef_12847 h s) (aux_sym_5163 H.L) (aux_sym_5829 A B h s) (aux_lem_14896 A B h s) aux_mem_lem_321 hG
    (hh.trans (H.aux_le_lem_9664 (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (AuxNs451.aux_lem_7908 F (aux_eq_lem_9149 A B) hG)
    (AuxNs451.aux_lem_7908 F (aux_eq_lem_6881 A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : aux_sym_10453 H K) : Prop :=
  ∀ Z : aux_sym_10453 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem AuxNs451.le (hr : A.AuxNs451 B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact AuxNs451.aux_lem_7908 F (hr.aux_lem_506 Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.aux_lem_19682 (h₁ : Le F h s G c A B) (h₂ : B.AuxNs451 C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (AuxNs451.aux_lem_7908 F (h₂.aux_lem_506 Z) hG) hc)

theorem AuxNs451.aux_lem_151 (h₁ : A.AuxNs451 B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (AuxNs451.aux_lem_7908 F (h₁.aux_lem_506 Z) hG).trans (h₂ Z)

theorem Le.aux_lem_506 (h₁ : Le F h s G c A B) (C : aux_sym_10453 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (AuxNs451.aux_lem_7908 F (aux_lem_19440 A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (AuxNs451.aux_lem_7908 F (aux_lem_29901 B C Z) hG) hc))

theorem Le.aux_lem_56 (h₁ : Le F h s G c A B) (C : aux_sym_10453 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (aux_lem_28099 C A).aux_lem_151 ((h₁.aux_lem_506 C hc hG).aux_lem_19682 (aux_lem_28099 B C) hc hG) hG

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448

import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace SchemeIntermediateFieldNs6

theorem aux_iff_lem_34 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ringHomEventuallyDef 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem aux_sym_356 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ringHomEventuallyDef 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem aux_lem_361 (h : algHomDef_4 q f a) (h' : algHomDef_4 q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ aux_sym_5398 (aux_sym_234 q)) : ∃ a, algHomDef_4 q f a := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem aux_sym_208 (h : algHomDef_4 q f a) : f ∈ aux_sym_5398 (aux_sym_234 q) := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  exact ((f1 _ _).1 h).1

theorem aux_iff_lem_6 (h : algHomDef_4 q f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 q) f := by
  obtain ⟨φ, f1, f2⟩ := (aux_sym_6007.fld_782 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : algHomDef_4 q f a) (h' : algHomDef_4 q g b) : algHomDef_4 q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : algHomDef_4 q f a) (h' : algHomDef_4 q g b) : algHomDef_4 q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem aux_sym_62 : algHomDef_4 q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (aux_sym_6007.fld_782 _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : algHomDef_4 q f a) (n : ℕ) : algHomDef_4 q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62
  | succ n ih => simpa [pow_succ] using mul ih h

theorem aux_decl_130 (h : algHomDef_4 q f a) (h0 : a ≠ 0) : algHomDef_4 q f⁻¹ a⁻¹ := by
  obtain ⟨aux_sym_1305, -, m⟩ := (aux_iff_lem_6 h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ aux_sym_1305] at this
  rwa [← eq_inv_of_mul_eq_one_right (aux_lem_361 this aux_sym_62)]

variable {y z : X}

theorem aux_lem_9223 (h : AuxNs5534 y f) (h' : AuxNs5534 y g) : AuxNs5534 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem aux_lem_13553 (h : AuxNs5534 y f) : AuxNs5534 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem aux_lem_18925 (s : z ⤳ y) (h : AuxNs5534 y f) : AuxNs5534 z f :=
  ⟨h.1, (aux_sym_6007.fld_1671 X).2.1 y z s h.2.1, (aux_sym_6007.fld_1671 X).2.1 y z s h.2.2⟩

end SchemeIntermediateFieldNs6

end aux_sym_5167.AuxNs99.aux_sym_5586

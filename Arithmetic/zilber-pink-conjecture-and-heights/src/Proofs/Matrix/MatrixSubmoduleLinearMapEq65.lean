import Proofs.Matrix.MatrixSubmodulePrimeDefs
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq7
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504 Complex
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79)
variable {n N m l l₀ : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct N} {L'' : MatrixSumStruct m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem aux_sym_8277 {c : ℂ} (h : ∀ σ : aux_sym_5908, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := aux_sym_6671.aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) h
variable (L L' Q) in
def aux_sym_8736 : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem aux_iff_lem_1783 : aux_sym_8736 L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec])).symm
theorem aux_sym_8736.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : aux_sym_8736 L' L'' Q') (b : aux_sym_8736 L L' Q) : aux_sym_8736 L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem aux_sym_8736.map (a : aux_sym_8736 L L' Q) (σ : aux_sym_5908) : aux_sym_8736 L L' (Q.map σ) := fun x y => by
  rw [← aux_eq_lem_4214 σ x, ← aux_eq_lem_4214 σ y, ← aux_eq_lem_8101, ← eq_of_matrix_complex_lem_243, ← eq_of_matrix_complex_lem_243, ← eq_of_matrix_complex_lem_243, a, aux_eq_lem_8101]
theorem aux_sym_8736.aux_decl_130 {L' : MatrixSumStruct n} {P P' : aux_sym_5046 n ℂ} (a : aux_sym_8736 L L' P) (e : P * P' = 1) : aux_sym_8736 L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem aux_mem_lem_2645 {H : AuxNs4060 N l} {x} (σ : aux_sym_5908) (h : x ∈ aux_sym_8497 H) : S σ x ∈ aux_sym_8497 H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem AuxNs1334.map {H : AuxNs4060 N l} {H₀ : AuxNs4060 n l₀} (q : AuxNs1334 H H₀ Q) (σ : aux_sym_5908) : AuxNs1334 H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, aux_iff_lem_1783.1 (aux_sym_8736.map q.aux_sym_1028 σ), fun v => let ⟨w, e⟩ := q.aux_sym_625 (S σ.symm v); ⟨S σ w, by rw [← eq_of_matrix_complex_lem_243, e, aux_eq_lem_4214]⟩,
    fun x h => by rw [← aux_eq_lem_4214 σ x, ← eq_of_matrix_complex_lem_243]; exact aux_mem_lem_2645 σ (q.aux_sym_1814 _ (aux_mem_lem_2645 _ h))⟩
theorem AuxStruct245.map {π} (h : AuxStruct245 L π) (σ : aux_sym_5908) : AuxStruct245 L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← complex_eq_lem_416, ← complex_eq_lem_416, ← aux_eq_lem_4214 σ x, ← aux_eq_lem_4214 σ y, ← aux_eq_lem_8101, ← eq_of_matrix_complex_lem_243, ← eq_of_matrix_complex_lem_243, h.r, aux_eq_lem_8101]
theorem AuxStruct245.aux_sym_4629 {π P P' : aux_sym_5046 n ℂ} {L' : MatrixSumStruct n} (h : AuxStruct245 L π) (a : aux_sym_8736 L L' P) (e : P * P' = 1) : AuxStruct245 L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← complex_eq_lem_416]
    rw [a.aux_decl_130 e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem aux_lem_18882 : auxDef_6029 := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.aux_sym_8571
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.aux_lem_5686] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ aux_sym_13 g.𝔱 ↔ x ∈ aux_sym_8497 g.H₀ := fun x => ⟨fun a => aux_mem_lem_1709 σ fun h b => mulVec_injective_of_isUnit u (by
    rw [aux_iff_lem_1783.2 hm, M.aux_eq_zero_lem_615 g.aux_sym_7269 _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.aux_sym_7269, σ, u, hm, k, fun τ => ⟨σ, σ, aux_iff_lem_1783.1 (((aux_iff_lem_1783.2 hm).aux_decl_130 e).mul ((aux_iff_lem_1783.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← aux_eq_lem_4214 τ x, ← eq_of_matrix_complex_lem_243]
  exact M.aux_mem_lem_2743 τ (c _ (aux_mem_lem_2645 _ a))

variable {D : AuxStruct54} {s : aux_sym_4504.AuxStruct242} {y y' : aux_sym_3583 D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : aux_sym_5046 s.s.N ℂ}
variable (s y E) in
structure aux_sym_2504 : Prop where
  aux_sym_625 : Function.Surjective E.mulVec
  lm : aux_sym_8736 D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.aux_sym_905 y' *ᵥ x = 0
  rk : (E * D.aux_sym_68 y).rank = s.s.m
  up : ∀ x, E *ᵥ D.aux_sym_68 y *ᵥ x ∈ submoduleDef_96 s.H ℂ (aux_sym_10112 s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ submoduleDef_96 s.H ℂ (aux_sym_10112 (-s.μ))ᶜ
theorem aux_iff_lem_1748 : AuxNs6498.Frame s.s y E ↔ aux_sym_2504 s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : aux_sym_5046 D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have aux_sym_3055 : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ aux_sym_10112 s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [aux_sym_10112, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have aux_sym_2416 : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (aux_sym_10112 (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [aux_sym_10112, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have aux_sym_9490 : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [AuxNs6498.Frame, r, ← s.hH.2.1, ← aux_iff_lem_1783, aux_sym_3055, aux_sym_2416, aux_sym_9490, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem aux_sym_2504.mul (f : aux_sym_2504 s y E) (a : Lie.AuxNs120 s.H.L g) (r : (g * E * D.aux_sym_68 y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.aux_sym_68 y' *ᵥ x ∈ submoduleDef_96 s.H ℂ (aux_sym_10112 s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ submoduleDef_96 s.H ℂ (aux_sym_10112 (-s.μ))ᶜ) : aux_sym_2504 s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.aux_sym_625 w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (aux_iff_lem_1783.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem aux_sym_2504.aux_sym_4629 (f : aux_sym_2504 s y E) (a : Lie.AuxNs120 s.H.L g) {G G' : aux_sym_5046 D.n ℂ} (b : aux_sym_6671.L.aux_sym_10576 D.L G) (e : G * G' = 1) (c : aux_sym_135 y' = G *ᵥ aux_sym_135 y)
    (k : g * E = E * G') : aux_sym_2504 s y' (g * E) := by
  have t : G' * D.aux_sym_905 y' = D.aux_sym_905 y * G' := by rw [AuxStruct54.aux_sym_905, b.aux_decl_130 e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.aux_sym_905 y' ^ 2 = D.aux_sym_905 y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.aux_sym_68 y' = D.aux_sym_68 y * G' := by simp [AuxStruct54.aux_sym_68, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [AuxStruct54.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem aux_lem_2054 {H : AuxNs4060 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : aux_sym_8736 D.L H.L E) {z} (e : E *ᵥ (-I • aux_sym_135 y) = z) (c : z ∈ aux_sym_8497 H) (x a) :
    (E *ᵥ D.aux_sym_68 y *ᵥ x) a = (aux_decl_274 H a z + aux_decl_274 H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + aux_decl_274 H a z - aux_decl_274 H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.aux_sym_905 y *ᵥ x) a = I * aux_decl_274 H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← aux_sym_422 c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [complex_eq_lem_416, AuxStruct54.aux_sym_905]
  simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(aux_decl_274 H a z + aux_decl_274 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(aux_decl_274 H a z - aux_decl_274 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem aux_sym_2504.co (f : aux_sym_2504 s y E) (c : E *ᵥ (-I • aux_sym_135 y) ∈ aux_sym_8497 s.H) : AuxNs165 s.H s.μ (E *ᵥ (-I • aux_sym_135 y)) := by
  generalize e : E *ᵥ (-I • aux_sym_135 y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → aux_decl_274 s.H a z + aux_decl_274 s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → aux_decl_274 s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.aux_sym_625 (aux_sym_8738 a)
    obtain ⟨p1, p2⟩ := aux_lem_2054 f.lm e c x a
    rw [u, show aux_sym_8738 a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → aux_decl_274 s.H a z + aux_decl_274 s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (aux_sym_5.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := aux_sym_10.aux_sym_2786 s.hH.1 a
  have v := k b
  rw [aux_sym_10.aux_eq_lem_16109 u, aux_lem_24452 s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : aux_sym_5898 D.n} {H₀ : AuxNs4060 D.n l₀} {P : aux_sym_5046 D.n ℂ}
namespace aux_sym_6412
variable (d : aux_sym_6412 D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem aux_sym_4565 : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem aux_sym_9299 (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem aux_sym_326 (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.aux_sym_4565, one_mulVec]
theorem aux_decl_389 : aux_sym_8736 H₀.L D.L P := aux_iff_lem_1783.2 d.hm
theorem aux_sym_741 {x} (h : x ∈ aux_sym_13 𝔱) : P⁻¹ *ᵥ x ∈ aux_sym_8497 H₀ := (d.aux_sym_1814 _).1 ((d.aux_sym_9299 x).symm ▸ h)
theorem aux_sym_3129 (c : ℂ) : c • aux_sym_135 D.y₀ ∈ aux_sym_13 𝔱 := Submodule.smul_mem _ _ (M.aux_sym_3800 d.aux_sym_7269.1.2.2)
theorem aux_sym_625 (f : aux_sym_2504 s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.aux_sym_625 v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.aux_sym_9299, e]⟩
theorem aux_lem_31087 (f : aux_sym_2504 s y E) (c : ∀ a ∈ 𝔱, AuxStruct67 s.H (E *ᵥ aux_sym_135 (aux_sym_8218 a))) : AuxNs1334 s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, aux_iff_lem_1783.1 (f.lm.mul d.aux_decl_389), d.aux_sym_625 f, fun x a => mulVec_mulVec x E P ▸
    M.aux_lem_4604 (W := (aux_sym_8497 s.H).comap E.mulVecLin) (fun t b => LT.aux_eq_lem_16066 t ▸ c t b) ((d.aux_sym_1814 x).2 a)⟩
theorem mem_of_matrix_complex_lem_3 {H : AuxNs4060 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : AuxNs1334 H H₀ (E * P)) {x} (h : x ∈ aux_sym_13 𝔱) : E *ᵥ x ∈ aux_sym_8497 H := by
  rw [← d.aux_sym_9299 x, mulVec_mulVec]; exact q.aux_sym_1814 _ (d.aux_sym_741 h)
theorem aux_sym_1319 (nil : subringISupDef) (f : aux_sym_2504 s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    aux_sym_2504 s D.y₀ (g * E) ∧ AuxNs1334 s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (aux_sym_5889 σ).1
  obtain ⟨k, aux_sym_5336, q⟩ := subring_complex_mem_of_matrix_lem nil σ d.σ (aux_iff_lem_1783.1 (f.lm.mul d.aux_decl_389)) (d.aux_sym_625 f)
  rw [← Matrix.mul_assoc] at q
  have c := d.mem_of_matrix_complex_lem_3 q (d.aux_sym_3129 (-I))
  have lm := (aux_iff_lem_1783.2 (γ.aux_lem_22736 aux_sym_5336).2).mul f.lm
  have aux_sym_6786 : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.aux_sym_625 v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := aux_lem_2054 lm rfl c
  have aux_sym_10146 : ∀ a, aux_decl_274 s.H a ((k * E) *ᵥ (-I • aux_sym_135 D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := aux_sym_6786 (aux_sym_8738 a)
    obtain ⟨m, u, v⟩ := LT.aux_sym_7358 D.mem (x := P *ᵥ aux_sym_8738 (q.row a).choose) (fun z => aux_ne_zero_lem_291 (by rw [← d.aux_sym_326 (aux_sym_8738 _), z, mulVec_zero])) (by
      rw [← d.aux_sym_9299 (aux_sym_135 _), ← complex_eq_lem_416, ← d.aux_decl_389, aux_eq_lem_7534 (d.aux_sym_741 (M.aux_sym_3800 d.aux_sym_7269.1.2.2)), mulVec_smul])
    rw [← d.aux_sym_9299 (-I • _), mulVec_mulVec, ← q.aux_sym_6188 (d.aux_sym_741 (d.aux_sym_3129 _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • aux_sym_135 D.y₀) = z at *
  obtain ⟨ν, v⟩ := aux_sym_10270 σ c fun a => by
    rcases aux_sym_10146 a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace aux_sym_10146 : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := aux_sym_10146 a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', aux_sym_1252, aux_sym_8663, -⟩ := σ.refine ν
  obtain ⟨k', aux_sym_5555, e⟩ := aux_sym_10.aux_lem_3476 γ.toAuxStruct77 aux_sym_5336
  obtain ⟨u, u1, w, ⟨aux_sym_3055, ω, aux_sym_2416, -⟩, u', aux_sym_8753, rfl⟩ := γ.aux_eq_lem_9023 (fun a b _ => r1 a b) (fun a b _ => aux_sym_1252 a b) aux_sym_5555
  obtain ⟨x, x1, e1⟩ := aux_sym_10.aux_lem_11867 γ.toAuxStruct77 u1
  obtain ⟨x', aux_sym_9368, e2⟩ := aux_sym_10.aux_lem_11867 γ.toAuxStruct77 aux_sym_8753
  have aux_sym_2778 := aux_mem_lem_1906 (γ.aux_le_lem_4187 (C := aux_sym_10149 s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := aux_mem_lem_1906 (γ.aux_le_lem_4187 (C := aux_sym_10149 ν) (fun a _ b => aux_sym_8663 a b.2) aux_sym_9368).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.aux_lem_22736 (mul_mem aux_sym_3055 aux_sym_5336)
  have f1 : aux_sym_2504 s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := aux_sym_6786 (x' *ᵥ (k * E) *ᵥ D.aux_sym_68 D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := aux_sym_6786 (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.aux_sym_68 D.y₀ *ᵥ a) fun i j => by
        rcases aux_sym_10146 i with o | o | o <;> simp [(p a i).1, v, o, aux_sym_10112] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases aux_sym_10146 i with o | o | o <;> simp [o, aux_sym_10112] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.aux_sym_68 D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases aux_sym_10146 i with o | o | o <;> simp_all only [aux_sym_10112, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases aux_sym_10146 i with o | o | o <;> simp_all only [aux_sym_10112, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨aux_sym_2778.1 _ (f.up b).1, aux_sym_2778.2 _ (f.up b').2⟩
  have aux_sym_1323 := q.mul (γ.aux_lem_22736 aux_sym_3055) (aux_iff_lem_2092.2 fun a b i j => aux_sym_2416 a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at aux_sym_1323
  choose t ht using aux_sym_1323.row
  obtain ⟨v', aux_sym_6589⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := aux_sym_10.aux_sym_10577 (H := s.H) v'
  have a2 := γ.aux_lem_22736 (aux_lem_7219 (Λ := ⊤) t1)
  have aux_sym_4428 : ∀ T, aux_sym_2003 s.H v' ∈ aux_sym_7328 s.H ℂ T := fun T => aux_iff_lem_2092.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (aux_lem_7219 t1) (mul_mem aux_sym_3055 aux_sym_5336), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    aux_sym_1323.mul a2 (aux_sym_4428 _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (aux_sym_2003 _ _)]
    exact ⟨aux_sym_4428 _ _ (f1.up a).1, aux_sym_4428 _ _ (f1.up a).2⟩
  · rw [aux_sym_2003, diagonal_mul, hb, aux_sym_10.aux_eq_lem_6988]
    exact aux_sym_6589 j
theorem tor {g g' : aux_sym_5046 D.n ℂ} (a : aux_sym_8736 D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ aux_sym_13 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * aux_sym_2003 H₀ u := by
  have h := aux_iff_lem_1783.1 ((d.aux_decl_389.aux_decl_130 d.r).mul (a.mul d.aux_decl_389))
  obtain ⟨y, m, -, r⟩ := aux_decl_305 d.σ
  obtain ⟨u, -, k⟩ := aux_sym_10.aux_sym_5469.1 ((aux_sym_5889 d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.aux_sym_4565]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((of_complex_lem_714 (d₀ := (aux_decl_274 H₀ · y)) (d := (aux_decl_274 H₀ · y))).1 (by
        rw [← complex_eq_lem_502 m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.aux_sym_1814 y).2 m), d.aux_sym_326]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end aux_sym_6412

end aux_sym_6671.aux_sym_6390.aux_sym_8820

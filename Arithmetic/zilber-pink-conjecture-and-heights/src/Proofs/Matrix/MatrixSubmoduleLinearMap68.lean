import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Matrix.MatrixSubmoduleLinearMapEq69
import Proofs.Matrix.MatrixSubmoduleLinearMapMem12
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39
import Proofs.Matrix.MatrixFinrankSubmodule27
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58
import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_8984
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_7646
open aux_sym_9078 (aux_sym_3628 AuxNs196 Lie aux_sym_822 aux_sym_5808)
open aux_sym_2832 (aux_sym_5776 aux_sym_2836 aux_sym_10858 aux_sym_267 submoduleDef_84)
open aux_sym_2281.B (aux_sym_3178 aux_sym_10856 aux_eq_lem_11820 sum_eq_lem_212 aux_eq_lem_14169 aux_lem_13279)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : aux_sym_2482 n} {μ₀ μ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

def aux_decl_170 {R : Type} [Zero R] (A : AuxNs196 (g + r) R) (C : AuxNs196 g' R) : AuxNs196 (g + g' + (r + 0)) R := aux_sym_5776 (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : AuxNs196 (g + r) R) (C C' : AuxNs196 g' R)
theorem aux_eq_lem_5233 : aux_decl_170 A C + aux_decl_170 A' C' = aux_decl_170 (A + A') (C + C') := aux_sym_2832.AuxNs5361.aux_eq_lem_11550 (g := g') (r := 0) A A' C C'
theorem aux_eq_lem_13748 : aux_decl_170 A C - aux_decl_170 A' C' = aux_decl_170 (A - A') (C - C') := aux_sym_2832.AuxNs5361.aux_eq_lem_1984 (g := g') (r := 0) A A' C C'
theorem aux_eq_lem_11609 (t : R) : t • aux_decl_170 A C = aux_decl_170 (t • A) (t • C) := aux_sym_2832.AuxNs5361.aux_eq_lem_7029 (g := g') (r := 0) A C t
theorem aux_lem_14446 : aux_decl_170 A C * aux_decl_170 A' C' = aux_decl_170 (A * A') (C * C') := aux_sym_2832.LT.AuxNs4376.aux_eq_lem_10236 (g := g') (r := 0) A A' C C'
theorem aux_lem_7538 {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (aux_decl_170 A C).map f = aux_decl_170 (A.map f) (C.map f) :=
  aux_sym_2832.LT.AuxNs4376.aux_eq_lem_6203 (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem aux_eq_lem_16354 (h : aux_decl_170 A C = aux_decl_170 A' C') : A = A' ∧ C = C' := aux_sym_2832.AuxNs5361.aux_eq_lem_10105 (g := g') (r := 0) h
end
theorem aux_lem_19280 {σ : aux_sym_3628 g'} : σ ∈ aux_sym_10858 g' 0 ↔ σ ∈ aux_sym_5808 g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem aux_lem_8145 (a : AuxStruct182) {σ : aux_sym_3628 g'} (h : σ ∈ aux_sym_5808 g') : aux_sym_2832.aux_sym_8744 (g := g') (r := 0) σ = aux_sym_267 (aux_sym_822 σ) := by
  have := congrArg aux_sym_2832.aux_sym_8626 (a.l.aux_sym_8447 g' 0 σ (aux_lem_19280.2 h)).2.2.1
  rw [((a.l.aux_sym_1008 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem aux_le_lem_3587 (𝔥 : Lie (g + r)) : aux_sym_2832.aux_decl_215 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem aux_sym_105 {k : ℕ} {x : aux_sym_3583 k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : aux_sym_135 ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ aux_sym_135 x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show aux_sym_135 ((2 : ℝ) • x) = (2 : ℂ) • aux_sym_135 x from funext fun i => by simp [aux_sym_135]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : AuxNs79 D μ₀ r B 𝔲) (c : aux_sym_2281.aux_sym_280 B.D.L B.D.y₀ g' m)
theorem complex_eq_lem_415 (x : aux_sym_3583 B.D.n ℝ) : aux_sym_267 (c.aux_sym_180 x) = aux_sym_3178 ℂ c (aux_sym_135 ((2 : ℝ) • x)) + aux_sym_10856 ℂ c (aux_sym_135 c.t) := by
  rw [aux_sym_2281.B.aux_eq_lem_5116, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [aux_sym_267, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, aux_sym_135]
theorem complex_eq_lem_333 (x w) : (aux_sym_3178 ℂ c x + aux_sym_10856 ℂ c w).map re = aux_sym_3178 ℝ c (re ∘ x) + aux_sym_10856 ℝ c (re ∘ w) := by
  ext; simp [aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply]
theorem complex_eq_of_linear_map_lem_8 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (aux_sym_3178 ℂ c x + aux_sym_10856 ℂ c w).map φ = aux_sym_3178 ℚ c (φ ∘ x) + aux_sym_10856 ℚ c (φ ∘ w) := by
  ext; simp [aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def aux_sym_5734 (R : Type) [Field R] : (aux_sym_3583 n R × aux_sym_3583 m R) →ₗ[R] AuxNs196 (g + g' + (r + 0)) R where
  toFun p := aux_decl_170 (ex R e.ρ p.1) (aux_sym_3178 R c (aux_sym_3042 R e.α *ᵥ p.1) + aux_sym_10856 R c p.2)
  map_add' p q := by
    simp only [aux_eq_lem_5233, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [aux_eq_lem_11609, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem aux_sym_3376 (x w) : aux_sym_5734 e c ℚ (x, w) = aux_decl_170 (e.ρ x) (aux_sym_3178 ℚ c (e.α *ᵥ x) + aux_sym_10856 ℚ c w) := congrArg (aux_decl_170 · _) (eq_of_matrix_linear_map_lem_5 e.ρ LinearMap.id x)
theorem complex_eq_of_linear_map_lem_4 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (aux_sym_5734 e c ℂ (x, w)).map φ = aux_sym_5734 e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [aux_sym_3376, ← eq_of_matrix_linear_map_lem_5, ← aux_eq_lem_13155, ← complex_eq_of_linear_map_lem_8]; exact aux_lem_7538 _ _ _ φ.map_zero
theorem aux_eq_lem_10419 (x w y v) : ⁅aux_sym_5734 e c ℚ (x, w), aux_sym_5734 e c ℚ (y, v)⁆ = aux_sym_5734 e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, aux_sym_3376, aux_sym_3376, aux_sym_3376, aux_lem_14446, aux_lem_14446, aux_eq_lem_13748, aux_sym_2281.B.aux_eq_lem_2687, (e.aux_sym_1028 x).2.2, aux_eq_lem_4675, map_zero, add_zero (aux_sym_3178 ℚ c _)]
theorem aux_eq_lem_1492 {x w y v} (h : aux_sym_5734 e c ℚ (x, w) = aux_sym_5734 e c ℚ (y, v)) : x = y := by
  rw [aux_sym_3376, aux_sym_3376] at h
  exact inj e (aux_eq_lem_16354 h).1 (aux_eq_lem_14169 c B.D.mem (aux_lem_13279 c w) (aux_lem_13279 c v) (aux_eq_lem_16354 h).2)
def AuxNs2662 (D : aux_sym_2482 n) (U : aux_sym_5898 n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem aux_sym_4998 : AuxNs2662 D ⊤ := fun _ _ _ _ => trivial
theorem aux_sym_2539 : AuxNs2662 D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : aux_sym_5898 n} (u : AuxNs2662 D U)
def auxDef_24 : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (aux_sym_5734 e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (aux_eq_lem_10419 e c p.1 p.2 q.1 q.2).symm⟩ }
theorem aux_iff_lem_338 {A} : A ∈ auxDef_24 e c u ↔ ∃ x ∈ U, ∃ w, aux_sym_5734 e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem complex_iff_lem_4 {x w} : aux_sym_5734 e c ℂ (x, w) ∈ aux_sym_2832.aux_sym_13 (auxDef_24 e c u) ↔ x ∈ submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ)) := by
  rw [aux_sym_2832.AuxNs5361.aux_lem_3956, aux_sym_6164.linear_map_complex_iff_of_submodule_lem]
  refine forall_congr' fun φ => ?_
  rw [complex_eq_of_linear_map_lem_4, aux_iff_lem_338]
  exact ⟨fun ⟨y, a, v, h⟩ => aux_eq_lem_1492 e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem aux_lem_4604 : aux_sym_2832.aux_sym_13 (auxDef_24 e c u) ≤ LinearMap.range (aux_sym_5734 e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(aux_decl_221 ℂ p.1, aux_decl_221 ℂ p.2), of_linear_map_lem_17 fun φ => ?_⟩
  have k : ∀ {N} (x : aux_sym_3583 N ℚ), φ ∘ aux_decl_221 ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [complex_eq_of_linear_map_lem_4, k, k, ← Prod.smul_mk, map_smul, ← eq_of_matrix_lem_18, one_smul]; rfl)
variable (a : AuxStruct182)
include a
theorem aux_sym_187 : ∀ A ∈ auxDef_24 e c u, aux_sym_2832.auxDef_2505 A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (aux_iff_lem_338 e c u).1 h
  obtain ⟨s, t, k⟩ := (e.aux_sym_1028 x).1
  rw [aux_sym_3376]
  exact ⟨(aux_sym_2832.AuxNs5361.aux_iff_lem_429 (g := g') (r := 0)).2 ⟨s, aux_sym_2281.B.aux_lem_26047 c a.G.f.fld_1852 _ ((aux_sym_2281.B.aux_iff_lem_1141 c _).2 ⟨_, _, rfl⟩)⟩, t,
    (aux_sym_2832.AuxNs5361.aux_iff_lem_94 (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : aux_sym_3583 B.D.n ℝ → aux_sym_3628 g'} (aux_sym_4565 : aux_sym_4729.B.aux_sym_10258 c τ)
include aux_sym_4565
theorem complex_eq_lem_347 (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_178 e τ μ ∈ aux_sym_10858 (g + g') (r + 0) ∧ aux_sym_2832.aux_sym_8744 (aux_sym_178 e τ μ) = aux_sym_5734 e c ℂ ((2 * I) • μ, aux_sym_135 c.t) := by
  obtain ⟨x, p, q⟩ := aux_sym_653 e h
  obtain ⟨k, -, k'⟩ := (a.l.fld_172 g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := aux_sym_4565 _ x.2
  have s := k.2 ⟨x.1, aux_lem_19280.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [aux_lem_8145 a o.1.1, o.2, complex_eq_lem_415, aux_sym_105.2 p, q]; rfl
theorem aux_decl_282 (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_2832.aux_sym_7570 (auxDef_24 e c u) (aux_sym_178 e τ μ) ↔ μ ∈ submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ)) := by
  obtain ⟨p, q⟩ := complex_eq_lem_347 e a aux_sym_4565 h
  rw [aux_sym_2832.aux_sym_7570, and_iff_right p, and_iff_right (aux_sym_187 e c u a), q, complex_iff_lem_4, Submodule.smul_mem_iff _ (by simp)]
variable (pt : aux_sym_2281.auxDef_2992)
include pt
theorem aux_sym_1139 {T} (h : aux_sym_2832.aux_sym_7570 (auxDef_24 e c u) T) : T ∈ aux_sym_178 e τ '' aux_sym_94 D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := aux_lem_4604 e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := aux_sym_2832.AuxNs5361.aux_sym_7739 (g := g') (r := 0) a.l.aux_sym_8447 h.1 k.symm
  obtain ⟨aux_sym_5336, -, aux_sym_5555⟩ := (a.l.fld_172 g r g' 0).1 s σ
  obtain ⟨m1, aux_sym_1112⟩ := aux_sym_5336.1 h.1
  obtain ⟨p, q⟩ := aux_eq_lem_16354 (k.trans (aux_sym_5555 h.1))
  replace q := q.trans (aux_lem_8145 a aux_sym_1112.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((aux_sym_2832.aux_sym_220.U.aux_lem_9343 a.G.f.fld_267).2 ⟨aux_sym_1112.2, (aux_sym_2281.B.aux_lem_33201 c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (complex_eq_lem_333 c _ _)⟩⟩)
  have z := (complex_lem_30 e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, aux_sym_105.1 (aux_eq_lem_14169 c B.D.mem (aux_lem_13279 c _) (aux_lem_13279 c _)
    (q.trans ((congrArg aux_sym_267 o.2).trans (complex_eq_lem_415 c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [aux_sym_178, ← z.2]
  exact congrArg (aux_sym_2836 (g := g') (r := 0) s) ((a.G.f.fld_267 g').2.1 (aux_sym_4565 x hx).1.1 aux_sym_1112.2 ((aux_sym_4565 x hx).2.trans o.2.symm))
theorem aux_sym_4418 (h : μ ∈ aux_sym_108 D μ₀ U) : aux_sym_2832.aux_sym_7570 (auxDef_24 e c u) (aux_sym_178 e τ μ) ∧ aux_sym_2832.aux_sym_179 (auxDef_24 e c u) (aux_sym_178 e τ μ) = aux_sym_178 e τ '' aux_sym_108 D μ₀ U := by
  have k := (aux_decl_282 e u a aux_sym_4565 h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.aux_lem_26489.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := aux_sym_1139 e u a aux_sym_4565 pt t
    exact ⟨ν, ⟨p, (aux_decl_282 e u a aux_sym_4565 p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (aux_decl_282 e u a aux_sym_4565 p.1).2 p.2
theorem top (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_2832.aux_sym_7570 (auxDef_24 e c aux_sym_4998) (aux_sym_178 e τ μ) ∧ aux_sym_2832.aux_sym_179 (auxDef_24 e c aux_sym_4998) (aux_sym_178 e τ μ) = aux_sym_178 e τ '' aux_sym_94 D μ₀ := by
  have k : aux_sym_108 D μ₀ ⊤ = aux_sym_94 D μ₀ := Set.ext fun _ => and_iff_left (aux_sym_6164.linear_map_complex_iff_of_submodule_lem.2 fun _ => trivial)
  exact k ▸ aux_sym_4418 e aux_sym_4998 a aux_sym_4565 pt (k.ge h)
theorem aux_decl_16 {𝔩 T} (h : aux_sym_2832.aux_sym_7570 𝔩 T) (s : aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_178 e τ '' aux_sym_94 D μ₀) :
    ∃ U, AuxNs2662 D U ∧ (aux_sym_108 D μ₀ U).Nonempty ∧ aux_sym_2832.aux_sym_179 𝔩 T = aux_sym_178 e τ '' aux_sym_108 D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : aux_sym_5898 n, ∀ x, x ∈ U ↔ ∃ w, aux_sym_5734 e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (aux_sym_5734 e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : AuxNs2662 D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, aux_eq_lem_10419 e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_178 e τ '' aux_sym_108 D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.aux_lem_26489.1 t).2.2
    rw [(complex_eq_lem_347 e a aux_sym_4565 p).2, aux_sym_2832.AuxNs5361.aux_lem_3956] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (aux_sym_6164.linear_map_complex_iff_of_submodule_lem.2 fun φ => (hU' _).2 ⟨_, complex_eq_of_linear_map_lem_4 e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (aux_sym_2832.aux_mem_lem_1481 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a aux_sym_4565 pt p.1
  obtain ⟨-, mt, aux_sym_10648, nz, -, un⟩ := (a.l.fld_1691 _ _).2.2 _ h.1
  obtain ⟨-, u1, aux_sym_8753, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have h_step_11793 := fun 𝔩 h => (a.l.fld_256 (g + g') (r + 0) 𝔩 (aux_sym_178 e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ auxDef_24 e c aux_sym_4998, ∀ Z ∈ auxDef_24 e c aux_sym_2539, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (aux_iff_lem_338 e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (aux_iff_lem_338 e c _).1 q
    rw [aux_eq_lem_10419, mulVec_zero]; exact map_zero _
  have aux_sym_7014 := (nz _ (aux_sym_187 e c aux_sym_2539 a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have aux_sym_619 := ((h_step_11793 _ aux_sym_7014 _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (aux_sym_2832.aux_subset_lem_45 (show auxDef_24 e c aux_sym_2539 ≤ auxDef_24 e c aux_sym_4998 from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(complex_eq_lem_347 e a aux_sym_4565 q).2, (complex_eq_lem_347 e a aux_sym_4565 p.1).2, ← map_sub, Prod.mk_sub_mk, complex_iff_lem_4, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      aux_sym_6164.linear_map_complex_iff_of_submodule_lem] at this
    rw [sub_eq_zero.1 (eq_zero_of_linear_map_lem_18 this)]
    exact aux_sym_2832.aux_mem_lem_1481 _ h.1).trans ((aux_sym_2832.aux_le_lem_2017 inf_le_right _).trans aux_sym_8753.le)
  obtain ⟨aux_sym_2778, y2⟩ := (h_step_11793 _ (h_step_11793 _ (aux_sym_10648 _ h).1 _ (aux_sym_10648 _ t1).1).1 _ aux_sym_7014).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at aux_sym_619
  rw [← (aux_sym_4418 e u a aux_sym_4565 pt p).2]
  refine (aux_sym_2832.aux_subset_lem_45 (fun A k => ?_) _).trans ((h_step_11793 _ aux_sym_2778 _ (aux_sym_10648 _ h).1).2.2.2.1.2
    (le_trans (by omega) (aux_sym_2832.aux_le_lem_2017 (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (aux_iff_lem_338 e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ auxDef_24 e c aux_sym_2539) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ auxDef_24 e c aux_sym_4998) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end AuxNs5875.aux_sym_8984

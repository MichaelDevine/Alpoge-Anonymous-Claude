import Proofs.Matrix.MatrixRingHomZmod7
import Proofs.MvPolynomial.MvpolyMatrixSubmodule60
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498 Complex
open L (aux_eq_lem_10312 aux_eq_lem_5927 aux_eq_zero_lem_1359 aux_sym_8511 complex_eq_lem_106 eq_of_matrix_lem_759 complex_eq_lem_278 aux_eq_lem_3627 aux_eq_lem_8861 aux_sym_5219 exp_mem_lem_9)
namespace aux_sym_8729
open scoped ComplexOrder in
theorem aux_decl_401 (D : AuxStruct54) : ∃ ε : aux_sym_5046 D.n ℂ, (∀ x, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.aux_sym_905 y).mulVecLin ↔ ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, aux_sym_7858⟩ := aux_sym_3763 (aux_eq_lem_3627 (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.aux_sym_905 y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((aux_sym_5219 D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : aux_sym_5046 D.n ℝ) ofReal = -(aux_sym_9261 D.L ℂ * (1 + (2 : ℂ) • D.aux_sym_905 D.y₀ ^ 2)) by
      rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_278]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [AuxStruct54.aux_sym_905, complex_eq_lem_106, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => aux_sym_7858 _ (fun x h => (m _).2 fun y t => ?_)
    (aux_eq_lem_8861 a)⟩
  have k := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) x
  rw [show ad D.L ℂ (aux_sym_135 y) *ᵥ x = 0 from (m x).1 h y t, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at k
  rw [aux_eq_lem_10312 a, mulVec_neg, mulVec_mulVec, AuxStruct54.aux_sym_905, k, show ad D.L ℂ x * ad D.L ℂ (aux_sym_135 y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 (aux_sym_135 y), show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from funext fun j => by
    simp [aux_sym_135, Pi.single_apply, apply_ite ofReal], complex_eq_lem_106, ← eq_of_matrix_lem_759, mulVec_neg, neg_eq_zero]
  exact complex_eq_zero_of_matrix_norm_lem _ _ y fun s => by
    rw [← aux_sym_8511, aux_eq_lem_10312, neg_eq_zero]
    exact (m x).1 h _ (exp_mem_lem_9 _ t)
end aux_sym_8729
open aux_sym_8729
theorem aux_sym_90 (aux_sym_3795 : aux_sym_2902.auxDef_306) : auxDef_3800 := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : aux_sym_5046 D.n v.V →+* aux_sym_5046 D.n ℂ := v.V.subtype.mapMatrix
  have aux_sym_403 : ∀ A : aux_sym_5046 D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = aux_decl_38 (aux_sym_3395 A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : aux_sym_5046 D.n ℚ), aux_decl_38 ((e : ℚ) • A) = (e : ℂ) • aux_decl_38 A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have aux_sym_6865 : ∀ (g : aux_sym_5046 D.n v.V) (z : aux_sym_3583 D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.AuxNs1714 σ y y' u → ∃ g g' : aux_sym_5046 D.n v.V, aux_sym_998 p g u ∧ f g * f g' = 1 ∧
      ∀ z : aux_sym_3583 D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, aux_sym_4542, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := matrix_exists_lem_6 c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := matrix_exists_lem_6 c q (C.wf _ _ _ _ aux_sym_4542).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (of_matrix_lem_211 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, aux_sym_6865 g z⟩⟩
    have := aux_sym_6865 g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * aux_decl_38 α = aux_decl_38 β * f g := aux_decl_336 (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← aux_sym_403, ← aux_sym_403, ← map_mul, ← map_mul,
      (a₁.mul (of_matrix_lem_211 A)).eq c q ((of_matrix_lem_211 B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := aux_decl_401 D
  have cm : f g * ε = ε * f g := mem_of_matrix_submodule_lem ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, aux_sym_5944⟩ := den (ε.map φ)
    have aux_sym_5944 : aux_sym_3395 Z = (t : ℚ) • ε.map φ := Matrix.ext aux_sym_5944
    refine aux_decl_336 (K := ℂ) t0 (show (t : ℂ) • (f g * aux_decl_38 (ε.map φ)) = (t : ℂ) • (aux_decl_38 (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← aux_sym_5944, ← aux_sym_403, ← map_mul, ← map_mul, (a.mul (of_matrix_lem_211 Z)).eq c q ((of_matrix_lem_211 Z).mul a)
      (aux_sym_3795 D C σ y y' u m Z fun s => aux_lem_3805 ?_)]
    rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_sym_5944, smul_mul_assoc, mul_smul_comm, eq_of_matrix_linear_map_lem_9 φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end aux_sym_6671.aux_sym_2206

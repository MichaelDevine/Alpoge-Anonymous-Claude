import Proofs.Measure.MeasureIntegrableIntegral
import Proofs.MvPolynomial.MvpolySubmoduleIdeal21
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace aux_sym_4033.aux_sym_8701
namespace AuxNs475
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : aux_sym_3661 S} {r : ℕ} {b : Fin r → S}

theorem aux_sym_9828 {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem aux_sym_35 (f : AuxNs564 h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_sym_205 (f : AuxNs564 h b) (j : Fin r) : h.D (b j) = 0 := by rw [← aux_sym_35 f j]; exact LinearMap.congr_fun h.aux_sym_3495 _

theorem aux_sym_8427 (f : AuxNs564 h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← aux_sym_35 f i, h.fld_2243, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem aux_sym_9570 (f : AuxNs564 h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, aux_decl_68 b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (aux_sym_9828 hu), map_add, e, inner_add_right, aux_sym_8427 f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem aux_sym_9845 {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : AuxNs564 h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, aux_decl_68 b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, aux_decl_68 b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => aux_decl_68 b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact aux_sym_9570 f (c ξ) (aux_sym_9845 (c η) (aux_sym_205 f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem aux_decl_782 (f : AuxNs564 h b) (y : Module.End ℂ S) : aux_decl_68 b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [aux_sym_205 f, map_zero, add_zero, aux_sym_8427 f]

theorem aux_sym_5902 (f : AuxNs564 h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : aux_decl_68 b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [aux_sym_9570 f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := aux_sym_9828 (aux_sym_9845 c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end AuxNs475

theorem aux_lem_14526 : mvpolyDef_200 → auxDef_12058 → aux_sym_223 → aux_sym_318 := by
  intro sh aux_sym_10448 cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.aux_sym_2727
  obtain ⟨θ, hθ⟩ := AuxNs475.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨aux_sym_7098, aux_sym_9858⟩ := aux_sym_10448 n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, AuxNs475.aux_decl_782 f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun aux_sym_4826 => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact AuxNs475.aux_sym_209 θ k d1 (aux_sym_9858 (aux_sym_7098.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ aux_sym_4826
    rw [← hD] at u0 s2
    obtain ⟨v, aux_sym_6589⟩ := AuxNs475.aux_sym_5902 f (c ξ) h0 u0
    rw [aux_sym_6589, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact AuxNs475.aux_decl_380 θ k ht
end aux_sym_4033.aux_sym_8701

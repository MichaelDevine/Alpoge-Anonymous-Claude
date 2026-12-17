module
public import Proofs.Matrix.MatrixDetLinearMapEq3
public import Proofs.General.AuxLemmas604

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

namespace AuxNs3265

variable {k : Type} [Field k] {𝒮 : AuxNs1802 k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : AuxNs400 𝒮 T) (y : T →+* A)

def aux_sym_14 (l : AuxNs214 𝒮) (w : 𝒮.AuxNs781 → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.aux_sym_9223.aux_sym_77 y (M.aux_sym_3970.linearMapDef_2 (M.aux_sym_9223.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def linearMapRingHomDef_2 (l : AuxNs214 𝒮) : (𝒮.AuxNs781 → A) →ₗ[A] A where
  toFun := aux_sym_14 M y l
  map_add' w w' := by
    simp only [aux_sym_14]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [aux_sym_14, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem aux_eq_lem_649 (l : AuxNs214 𝒮) (w : 𝒮.AuxNs781 → A) : linearMapRingHomDef_2 M y l w = aux_sym_14 M y l w := rfl

theorem aux_eq_lem_1148 (l : AuxNs214 𝒮) (ω : M.aux_sym_3970.aux_sym_4531) : y (aux_sym_2944 M l ω) = aux_sym_14 M y l (M.aux_sym_9223.aux_sym_77 y ω) := by
  rw [matrix_det_eq_lem_107, RingHom.map_det, aux_sym_14]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, aux_sym_2482.aux_sym_5061.aux_sym_77]

theorem aux_eq_lem_8852 (l : AuxNs214 𝒮) (ω : M.aux_sym_3970.aux_sym_4531) :
    y (aux_sym_2944 M l ω) = linearMapRingHomDef_2 M y l (M.aux_sym_9223.aux_sym_77 y ω) := by
  rw [aux_eq_lem_649, aux_eq_lem_1148]

end AuxNs3265

open AuxNs3265 in
public theorem aux_lem_14935 : AuxNs3265 := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ aux_sym_8036
  obtain ⟨δ, h_step_16134, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).aux_sym_3970.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at aux_sym_8036
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp aux_sym_8036
  obtain ⟨Ψ, h_step_49974, h_step_39156⟩ := aux_sym_5167.aux_sym_6953.AuxNs60.aux_lem_26747 p _ _ _ _ _ _ _ _ (𝒜.loc a).aux_sym_3970
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.AuxNs781 → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have aux_sym_1515 : ∀ b ϑ, Φ b ((𝒜.loc a).aux_sym_9223.aux_sym_77 y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, aux_sym_2482.aux_sym_5061.aux_sym_77, Algebra.smul_def, he]
  obtain ⟨w, h_step_21501⟩ : ∃ w : Fin 𝒮.dim → 𝒮.AuxNs781 → A, ∀ a', w a' = (𝒜.loc a).aux_sym_9223.aux_sym_77 y (h_step_16134 f a') +
      ∑ i, ξ i • (𝒜.loc a).aux_sym_9223.aux_sym_77 y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).aux_sym_3970.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).alg_hom_fld_30, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).aux_sym_3970.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [h_step_21501, map_sum, aux_sym_1515, h_step_39156 _ _ _ (hϖ f).1, h_step_39156 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).aux_sym_3970.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have aux_sym_7047 : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      linearMapRingHomDef_2 (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, sumDef_46, map_sum, map_mul, map_pow, aux_eq_lem_8852, hc, h_step_21501, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam aux_sym_6910
  obtain ⟨aux_sym_9454, h_step_7449⟩ : ∃ aux_sym_9454 : 𝒮.AuxNs781 → A, aux_sym_9454 = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have aux_sym_6647 : ∀ l, aux_sym_14 (𝒜.loc a) y l aux_sym_9454 = 0 := by
    intro l
    have h := congrFun aux_sym_6910 l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_7047, Pi.zero_apply] at h
    rw [← aux_eq_lem_649, h_step_7449, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have h_step_26873 : aux_sym_9454 ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).aux_sym_9223.aux_sym_77 y ((𝒜.loc a).aux_sym_3970.linearMapDef_2 ((𝒜.loc a).aux_sym_9223.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim aux_sym_9454 fun b =>
        (𝒜.loc a).aux_sym_9223.aux_sym_77 y ((𝒜.loc a).aux_sym_3970.linearMapDef_2 ((𝒜.loc a).aux_sym_9223.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := aux_sym_5167.aux_sym_6953.AuxNs60.aux_lem_9601 A _ _ _ hli
    apply hγ
    have h := aux_sym_6647 (β, γ)
    rw [aux_sym_14] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have aux_sym_5181 : ∀ b, Φ b aux_sym_9454 = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [aux_sym_1515, h_step_49974, map_zero]))) h_step_26873
  have h_step_53620 : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := aux_sym_5181 b
    simp only [h_step_7449, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).aux_sym_3970.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have aux_sym_6395 : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).aux_sym_3970.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).alg_hom_fld_30, hy, frobenius_def]
    exact pow_ne_zero p hD
  have aux_sym_6589 : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using h_step_53620 b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero aux_sym_6395 aux_sym_6589) j

import Proofs.Galois.GaloisIntermediateFieldPolyEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs2578
open Matrix Complex aux_sym_6671.L
open NormedSpace (exp)
variable {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {u u' : aux_sym_5046 D.n ℂ}

theorem aux_sym_9322 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def aux_sym_3063 (u : aux_sym_5046 D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, aux_sym_10408 D.L (aux_sym_135 x) v → aux_sym_10408 D.L (aux_sym_135 x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem complex_lem_111 (h : aux_sym_3063 D u) (Z : aux_sym_3583 D.n ℝ) : aux_sym_3063 D (u * ad D.L ℂ (aux_sym_135 Z) - ad D.L ℂ (aux_sym_135 Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (aux_sym_9322 ((((complexDef_523 (aux_decl_427 D.L (aux_sym_135 x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (aux_sym_135 Z) = ad D.L ℂ (aux_sym_135 (t • Z)) := by
    rw [show aux_sym_135 (t • Z) = (t : ℂ) • aux_sym_135 Z from funext fun _ => ofReal_mul _ _, aux_sym_8511, coe_smul]
  have c : exp (ad D.L ℂ (aux_sym_135 (t • Z))) *ᵥ aux_sym_135 x = aux_sym_135 (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [eq_of_matrix_lem_759, complex_eq_lem_106]
    exact congrArg (· *ᵥ aux_sym_135 x) (NormedSpace.map_exp (ofRealHom.mapMatrix : aux_sym_5046 D.n ℝ →+* aux_sym_5046 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := exp_eq_lem_88 (ad D.L ℂ (aux_sym_135 (t • Z)))
  have g := exp_lem_16 (L := D.L) (aux_sym_135 (t • Z))
  have k := (g.aux_decl_130 i).up (mul_eq_one_comm.1 i) (h _ (exp_mem_lem_9 (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (aux_sym_135 x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem aux_decl_178 {c : aux_sym_3583 D.n ℂ} (h : aux_sym_3063 D (ad D.L ℂ c)) (m : x ∈ D.X) : D.aux_sym_905 x *ᵥ c = 0 := by
  let N : Submodule ℂ (aux_sym_3583 D.n ℂ) :=
    { carrier := {c | aux_sym_3063 D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [aux_sym_5935, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [aux_sym_8511, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from funext fun k => by
      simp [aux_sym_135, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (aux_sym_3063 D) (aux_eq_lem_5927 c _)).mpr (complex_lem_111 a _))
  have p : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ m
  have aux_sym_3044 := aux_lem_30361 p
  have aux_sym_6589 : ∀ a, aux_decl_427 D.L (aux_sym_135 x) *ᵥ a = I • ad D.L ℂ (aux_sym_135 x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ b = -((aux_decl_427 D.L (aux_sym_135 x) *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b) := fun a b => by
    rw [aux_sym_6589, aux_sym_6589, smul_dotProduct, aux_eq_lem_8861, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have aux_sym_9003 : ∀ c ∈ N, ∀ v, aux_decl_427 D.L (aux_sym_135 x) *ᵥ v = -v → v ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (aux_sym_135 x)
    rw [aux_sym_10408.wt aux_sym_3044 (a x m v (by
      simp only [aux_sym_10408, complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), aux_sym_6589, aux_sym_6513, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, aux_eq_lem_8861, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, aux_sym_6589, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : aux_decl_427 D.L (aux_sym_135 x) *ᵥ c ∈ N := by
    rw [aux_sym_6589, aux_eq_lem_10312]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : aux_decl_427 D.L (aux_sym_135 x) *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ c = -(aux_decl_427 D.L (aux_sym_135 x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact aux_sym_9003 c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, aux_sym_3044, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((aux_sym_6589 c).symm.trans (nd _ fun z => (trace_eq_lem_82 _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize aux_decl_427 D.L (aux_sym_135 x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 z (_ *ᵥ q), mulVec_neg, aux_eq_lem_10312 d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_lem_3627, aux_sym_9003 _ (id _ r t) d d2]]
  simp
theorem triv (a : aux_sym_10576 D.L u) (e : u * u' = 1) (h : aux_sym_3063 D u) (Z : aux_sym_3583 D.n ℝ) (m : x ∈ D.X) :
    D.aux_sym_905 x *ᵥ (u *ᵥ aux_sym_135 Z - aux_sym_135 Z) = 0 := aux_decl_178 (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (complexDef_523 (aux_decl_427 D.L (aux_sym_135 z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, aux_sym_6328, sub_mul, ← a]
  exact complex_lem_111 h Z z k w c) m
theorem of_mvpoly_complex_lem_87 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) {S : Set (aux_sym_3583 D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.aux_sym_68 x) * u * D.aux_sym_68 x = 0) : aux_sym_3063 D u := by
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, aux_sym_10408 D.L (aux_sym_135 x) v → aux_sym_10408 D.L (aux_sym_135 D.y₀) (aux_sym_7377 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, aux_sym_10408 D.L (aux_sym_135 D.y₀) v → aux_sym_10408 D.L (aux_sym_135 x) (aux_sym_7377 (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      aux_sym_7377 (ad D.L ℂ (D.co D.y₀ x)) * aux_sym_7377 (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ aux_sym_3129).2 x m
    have aux_sym_10146 := ((aux_sym_1524 D).2.2 _ aux_sym_3129).2.1 _ c1
    have g := complex_lem_91 aux_sym_10146
    have i := aux_eq_lem_1726 aux_sym_10146
    have t := aux_sym_10408.aux_sym_1626 (aux_lem_30361 (connectedComponentIn_subset _ _ m)) (g.aux_sym_3044 i (aux_lem_30361 D.mem)) (by
      rw [aux_sym_10408, ← aux_eq_lem_15987]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.aux_decl_130 i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (aux_sym_135 D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, aux_sym_7377 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_3583 D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((complexDef_523 (aux_decl_427 D.L (aux_sym_135 D.y₀)) - 1) * aux_sym_7377 (-ad D.L ℂ ξ) * u * aux_sym_7377 (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((complexDef_523 (aux_decl_427 D.L (aux_sym_135 D.y₀)) - 1).map MvPolynomial.C * aux_sym_7377 (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      aux_sym_7377 (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : aux_sym_5046 D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (AuxNs3977.aux_eq_lem_10227 (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, aux_sym_7377, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [aux_sym_10408, ← aux_eq_lem_15987] at q ⊢
  have r := congrArg (· *ᵥ aux_sym_7377 (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end aux_sym_6671.H.AuxNs2578

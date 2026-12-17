import Proofs.Matrix.MatrixFinrankSubmoduleNeZero
import Proofs.Galois.GaloisIntermediateFieldNumberField58

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2639.R
open aux_sym_10278 (aux_sym_9701)
open NormedSpace (exp)
variable {S : aux_sym_10109} {D : AuxStruct54} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {U V W : aux_sym_5898 D.n} {e : aux_sym_5046 D.n ℂ}
theorem aux_lem_14916 (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) : auxDef_8059 := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.aux_sym_10587 aux_lem_8125 c2 m0 aux_sym_8421 h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.aux_lem_15314 h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => aux_lem_30736 ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (aux_sym_9260 (dvd_mul_left M 3) (q σ (aux_iff_lem_440.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : aux_sym_6650 D.n K) : ∃ M : aux_sym_6650 D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : aux_sym_3583 D.n ℂ →ₛₗ[f] aux_sym_3583 D.n K),
    fun _ => .rfl⟩
theorem aux_lem_4959 (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ aux_sym_13 (aux_sym_251 D V), ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_1028 D.L a b ∈ aux_sym_13 (aux_sym_251 D W) :=
  aux_mem_lem_556 fun a u b v => by
    rw [aux_eq_lem_10312]
    exact neg_mem (aux_mem_lem_2654 (fun a u => by rw [aux_eq_lem_10312]; exact neg_mem (aux_mem_lem_2654 (fun b v => aux_le_lem_5559 (h a u b v)) b v)) a u)
theorem mem_of_complex_lem_149 {X : aux_sym_5046 D.n ℂ} (c : X ∈ aux_decl_138 D.L ℂ) : ∀ a ∈ aux_sym_13 (aux_sym_251 D U), X *ᵥ a ∈ aux_sym_13 (aux_sym_251 D U) := aux_mem_lem_651 (fun _ w => aux_mem_lem_880 w) c
theorem aux_decl_243 (ty : finrankSubmoduleLinearMapDef_2) (aux_sym_5615 : auxDef_11148) (ex : AuxNs5436 D U y) (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (h : aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e) {M : aux_sym_6650 D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_1028 D.L a b ∈ aux_sym_13 (aux_sym_251 D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ aux_decl_138 D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (aux_sym_13 (D.aux_decl_364 y) : Set _)),
      Lie.AuxNs120 D.L g ∧ ∀ a ∈ M, aux_sym_1028 D.L (σ ∘ (g *ᵥ (-I • aux_sym_135 y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨aux_sym_1372, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, aux_sym_5719, aux_sym_3314, v6⟩ := aux_sym_5615 D _ y (aux_lem_12019 ex.1.1) aux_sym_1372
  obtain ⟨-, ε, σ, _, ν, i, -, h_step_53079, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (iff_of_complex_lem_116.2 h) v1 v2 v3 aux_sym_5719 aux_sym_3314 v6
  replace h_step_53079 : ε ∈ aux_decl_138 D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (aux_decl_138 D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => aux_mem_lem_1184 (aux_sym_3892.2 w)) h_step_53079
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := t σ
  obtain ⟨Y, aux_sym_6754, aux_sym_10151⟩ := (aux_sym_8566.aux_lem_19315 D V y (aux_lem_4423 v1) x).1 v3
  obtain ⟨G, aux_sym_4870, cg, aux_sym_5889⟩ : ∃ G, Lie.AuxNs120 D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • aux_sym_135 x)) = σ ∘ (g *ᵥ (-I • aux_sym_135 y)) := by
    have aux_sym_1889 := mul_eq_one_comm.1 (exp_eq_lem_88 (ad D.L ℝ Y))
    rw [← aux_eq_lem_14178] at aux_sym_1889
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, of_ring_hom_lem_197 σ.toRingHom ((submonoidDef_6 D.L).mul_mem g2 (of_ring_hom_lem_197 ofRealHom
      ⟨.of_mul_eq_one _ aux_sym_1889, exp_lem_16 _⟩)), fun X u => of_complex_lem_519 σ fun v => ?_, by
        rw [← aux_eq_lem_12904, ← mulVec_mulVec, mulVec_smul _ _ (aux_sym_135 x), ← eq_of_matrix_lem_759, aux_sym_10151, mulVec_mulVec y, aux_sym_1889, one_mulVec]⟩
    have q : ∀ a ∈ aux_sym_13 V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => aux_mem_lem_1145 τ).aux_lem_290 s
          (aux_mem_lem_556 v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact aux_sym_3892.1 (aux_sym_10330 σ.symm.toRingHom h_step_53079) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (aux_lem_27600 (aux_le_lem_7911 v1) w)).mul_right
      (aux_lem_15956 (complex_eq_lem_106 (L := D.L) (-Y) ▸ (q _ (aux_sym_3800 (neg_mem aux_sym_6754))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← aux_eq_lem_12904, ← aux_eq_lem_12904, ← aux_eq_lem_12904, ← aux_eq_lem_12904,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have aux_sym_6690 := mulVec_injective_iff_isUnit.2 aux_sym_4870.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, aux_sym_1112⟩ := aux_sym_4448 aux_sym_5719.1 aux_sym_5719.2.2 σ
  generalize σ ∘ (-I • aux_sym_135 x) = μ at d aux_sym_5889 m1 aux_sym_1112
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (ne_zero_of_finrank_linear_map_lem_3 (W := M.comap G.mulVecLin) (fun v => ?_) (h.aux_lem_290 s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, aux_sym_9368, aux_sym_9616⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ aux_sym_9368), fun z => aux_sym_9616 (aux_sym_6690 (z.trans (mulVec_zero G).symm))⟩
  · simp only [aux_eq_lem_2242 h_step_53079, ← mulVec_mulVec, ← aux_eq_lem_14165 h_step_53079, ii]
    exact congrArg _ (aux_sym_1112 v)
  · rw [aux_sym_1028, aux_eq_lem_2242 h_step_53079, ← mulVec_mulVec]
    exact mem_of_complex_lem_149 h_step_53079 _ (aux_mem_lem_556 v2 μ (aux_lem_27600 v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, aux_sym_10576.aux_sym_1028 aux_sym_4870.2, cg ε (.inr rfl), aux_sym_5889, aux_eq_lem_2242 h_step_53079, ← mulVec_mulVec]
    exact c ε h_step_53079 _ (aux_sym_8244 _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => aux_sym_6690 (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [aux_sym_10576.aux_sym_1028 aux_sym_4870.2, aux_eq_lem_10312, mulVec_sub, ce, aux_sym_6328, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.aux_sym_47 s (n _ u) ((ce a).symm.trans (congrArg _ ((linear_map_iff_lem_3 h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (aux_lem_273 aux_sym_4870).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), aux_sym_6690 ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem mem_of_prime_lem_88 (aux_sym_5655 : F.AuxNs5713) (on : aux_sym_2281.auxDef_3747) (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (aux_sym_3795 : auxDef_306) (aux_sym_8421 : aux_sym_3388) (aux_sym_5615 : auxDef_11148) (X : aux_sym_2639.Ext S) (ty : finrankSubmoduleLinearMapDef_2) (aux_sym_6360 : auxDef_13449)
    (aux_sym_8942 : linearMapPrimeDef) (aux_sym_5381 : linearMapPrimeDef_3 S) (aux_sym_10199 : (S.C D).AuxStruct101 k y) (ex : AuxNs5436 D U y) (aux_sym_6281 : aux_sym_10920 D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, aux_sym_10744 ℚ_[l] x ∈ aux_decl_27 l (S.C D) k y := by
  obtain ⟨D₁, φ, aux_sym_2211, aux_sym_5923, H⟩ := aux_sym_5170 (l := l) on aux_sym_4002 aux_sym_8421 aux_sym_8942 aux_sym_5381 X aux_sym_6360 ex aux_sym_6281 aux_sym_10199
  obtain ⟨σ₀⟩ := AuxNs4533.aux_lem_11617 l
  obtain ⟨𝔏, h_step_46610⟩ := pull σ₀.toRingHom (aux_sym_3262 l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : aux_sym_3583 D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = aux_sym_1197 l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (aux_sym_1197 l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := aux_lem_19479 aux_sym_5655 ex.1
  have am := aux_lem_32166 aux_sym_10199.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, aux_sym_1028 D.L a b ∈ 𝔏 := fun a u b v => (h_step_46610 _).2 (by
    rw [aux_eq_lem_2050, aux_eq_lem_10227]; exact E7.aux_iff_lem_1782.1 (aux_le_lem_9264 aux_sym_3795 ((h_step_46610 a).1 u)) _ ((h_step_46610 b).1 v))
  have dl : D.aux_sym_1508 (D.aux_decl_364 y) ≤ D.aux_decl_364 y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := aux_lem_4959 fun a u => aux_iff_lem_523.1 (aux_le_lem_7911 (aux_lem_2987 ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, aux_sym_1183⟩ := s.aux_decl_456
  refine fun x u => mem_of_submodule_alg_hom_lem_5 (B := auxDef_8242 l) (Set.mem_of_eq_of_mem ((eq_of_ring_hom_lem_31 (aux_sym_1197 l) x).trans (eq_of_ring_hom_lem_31 σ₀.toRingHom x).symm) ((h_step_46610 _).1 ?_))
  rw [← complex_eq_lem_346, ← aux_sym_1183 _ (R.aux_lem_15541 (aux_le_lem_5559 u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have h_step_41578 : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ aux_sym_13 (aux_sym_6519 D (D.aux_decl_364 y) (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y))) ⊓ aux_sym_9307 D.L (aux_sym_13 (aux_sym_251 D U))).map e.mulVecLin :=
    aux_sym_1139 s h aux_sym_2211 aux_sym_5923 κ (P := fun a₁ => ∃ g ∈ aux_sym_6952 l (S.C D) k y, ∃ a, aux_sym_5128 D.L g a ∧ ad D.L ℚ_[l] a * aux_sym_3042 ℚ_[l] φ = aux_sym_3042 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, aux_eq_lem_10227, eq_of_matrix_ring_hom_lem_15] at r'
        have z : ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_1028 D.L (κ ∘ a - aux_sym_3042 ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := aux_lem_7480 (V := ⊥) fun b v => aux_lem_21184
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - aux_sym_3042 ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := aux_sym_5923.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← aux_sym_2247, ← aux_eq_lem_14165 (aux_mem_lem_1184 (aux_sym_3892.2 w)), ← aux_sym_2247,
              mulVec_mulVec (aux_sym_10744 ℂ c), aux_sym_6328, Matrix.sub_mul, r', aux_sym_2211.aux_decl_221 ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : aux_sym_3042 ℂ φ *ᵥ (κ ∘ a₁) ∈ aux_sym_13 (aux_sym_251 D U) := aux_sym_9875 (V := (aux_sym_13 (aux_sym_251 D U)).comap (aux_sym_3042 ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, aux_sym_2247, ← complex_eq_lem_346]; exact R.aux_lem_15541 (aux_le_lem_5559 (aux_sym_5923.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(h_step_46610 _).2 (hκ a ▸ aux_mem_lem_1246 (lie_mem' m q)), mem_of_ring_hom_complex_lem_13 t1 X.aux_sym_3262.2.2.2.2.1 aux_sym_10199.1 m q κ⟩, E7.aux_iff_lem_1782.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.aux_sym_115 fun b => (h.aux_sym_6198 _ b).trans (s.aux_sym_5201 _ (fun c v => by
            rw [aux_sym_1028, aux_eq_lem_10312, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [aux_sym_1028, aux_sym_6328, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → aux_sym_1028 D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ aux_sym_13 (aux_sym_251 D (D.aux_sym_1508 (D.aux_decl_364 y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := h_step_41578 b
    obtain ⟨a', p', q'⟩ := h_step_41578 b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, aux_mem_lem_556 (aux_lem_21228 (aux_lem_4423 am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.aux_iff_lem_1782.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ aux_sym_13 (aux_sym_251 D (D.aux_sym_1508 (D.aux_decl_364 y)))).map e.mulVecLin := by
    obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => aux_sym_9368 (h.aux_eq_zero_lem_871 s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.aux_sym_47 s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.aux_sym_407 b (p ▸ h.le b) x x1) q
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : ∃ x ∈ 𝔏 ⊓ aux_sym_13 (aux_sym_251 D (D.aux_sym_1508 (D.aux_decl_364 y))), e *ᵥ x = x ∧ x ≠ 0 := aux_decl_243 ty aux_sym_5615 ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(h_step_46610 _).2 (by rw [aux_eq_lem_2050]; exact aux_mem_lem_1349 (aux_sym_10330 _ c) _ ((h_step_46610 a).1 u.1)), mem_of_complex_lem_149 c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, aux_sym_5944, q, -, H⟩ := aux_sym_3163 X.aux_sym_3262.2.2.2.1 aux_sym_10199 (σ.trans σ₀)
      have m := list_prod_mem_of_submonoid_lem (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (aux_sym_13 (D.aux_decl_364 y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (aux_sym_5944 i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (aux_sym_13 (D.aux_decl_364 y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => aux_sym_3800) (aux_sym_5944 i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, list_prod_mem_of_submonoid_lem (P := submonoidDef_6 D.L) (fun i => (aux_sym_5944 i).2) fun _ a => a, fun a u => ⟨(h_step_46610 _).2 ?_, aux_lem_4959 (V := D.aux_decl_364 y) (W := D.aux_sym_1508 (D.aux_decl_364 y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (aux_lem_27600 aux_le_lem_5559 (aux_mem_lem_1145 σ (aux_sym_10934 (Set.forall_mem_image.2 (aux_mem_lem_556 am.2.1)) m _
          (Submodule.smul_mem _ _ (aux_sym_3800 am.2.2))))) a u.2⟩⟩
      have := mem_of_submodule_lem_23 aux_sym_3795 H ((h_step_46610 a).1 u.1) (submodule_mem_of_ring_hom_lem σ₀.toRingHom (aux_sym_4674.2 (aux_lem_3956.1 u.2)))
      rw [q] at this
      rw [aux_eq_lem_2050, aux_eq_lem_10227]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z aux_sym_7014.1 aux_sym_619 aux_sym_2634 _
  obtain ⟨a', p, q⟩ := o a
  rw [h.aux_sym_47 s (s.sub a u) w, ← q, mulVecLin_apply, ← h.aux_sym_47 s (n a' p.2) w]
  exact lb a' p.1 b v
theorem aux_lem_5062 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (on : aux_sym_2281.auxDef_3747) (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (aux_sym_3795 : auxDef_306) (aux_sym_8421 : aux_sym_3388) (aux_sym_5615 : auxDef_11148) (S : aux_sym_10109) :
    auxDef_12588 S := fun X ty aux_sym_6360 aux_sym_8942 aux_sym_5381 D y k U aux_sym_10199 ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (aux_decl_27 l (S.C D) k y).zero_mem
  obtain ⟨V, V', aux_sym_6281, t, -, e, lt⟩ := split aux_sym_10256 aux_sym_5791 aux_sym_5655 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((aux_decl_27 l (S.C D) k y).add_mem (mem_of_prime_lem_88 aux_sym_5655 on aux_sym_4002 t1 aux_sym_3795 aux_sym_8421 aux_sym_5615 X ty aux_sym_6360 aux_sym_8942 aux_sym_5381 aux_sym_10199
    (aux_lem_3925 ex aux_sym_6281.1.1 (le_sup_left.trans e.ge)) aux_sym_6281 l a p) (ih V' lt (aux_lem_3925 ex t lt.le) b q))
end aux_sym_6671.E7

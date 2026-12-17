import Proofs.Polynomial.PolyMatrixTraceLe3
import Proofs.Matrix.MatrixSubmoduleLinearMap66
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MatrixTraceNs8
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657
variable {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ}

theorem aux_sym_119 (aux_sym_2 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) : aux_sym_9224 e := ⟨(aux_sym_2 D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((aux_sym_2 D e h).2.1 (aux_sym_135 v)).1
    rw [← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), MatrixSubmoduleNs20.aux_eq_lem_15514 aux_sym_2 h⟩
theorem aux_decl_443 (aux_sym_5655 : F.AuxNs5713) (D : AuxStruct54) : ∃ V, D.AuxNs458 V D.y₀ ∧ D.aux_sym_179 V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (aux_sym_5655 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, aux_lem_29828⟩⟩)⟩
theorem aux_sym_5923 (el : nhdsNormExpDef) (h : submoduleDef_111 D e) {V} (t : D.AuxNs458 V D.y₀) (s : D.aux_sym_179 V D.y₀ = D.X) (x) : e *ᵥ x ∈ aux_sym_4713 V :=
  Submodule.span_le.2 (fun y hy => aux_sym_2070.2 ((el D).2.2.2.2 V t s y hy).1 (aux_lem_32166 hy).2.2) (h.2 x).1
theorem aux_decl_76 (h : submoduleDef_111 D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (aux_sym_5248 D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem aux_decl_187 (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (h : submoduleDef_111 D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : aux_sym_9710 D g) :
    aux_sym_3042 K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * aux_sym_3042 K g := by
  obtain ⟨e', i, -, b, -⟩ := aux_sym_2 D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← MatrixSubmoduleNs20.aux_eq_lem_15695 aux_sym_8116 h i, show aux_sym_4062 g = aux_sym_3042 ℝ g from rfl, alg_hom_eq_lem_121] at this

theorem nhds_eq_of_alg_hom_lem (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_8248 : algHomDef_153) (aux_sym_5655 : F.AuxNs5713) (he : submoduleDef_111 D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.aux_sym_3590 c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n K)
    (h1 : ∀ q ∈ U, N.AuxNs120 D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, aux_sym_9710 D g → ∀ q ∈ U, aux_sym_4062 g *ᵥ q ∈ U → aux_sym_4062 g *ᵥ c ∈ U →
      η (aux_sym_4062 g *ᵥ q) * aux_sym_3042 K g * (η q)⁻¹ * p = η (aux_sym_4062 g *ᵥ c) * aux_sym_3042 K g * (η c)⁻¹ * p) :
    ∃ u, N.AuxNs120 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, aux_sym_9710 D g → U ∈ 𝓝[D.X] (aux_sym_4062 g *ᵥ c) → η (aux_sym_4062 g *ᵥ c) * aux_sym_3042 K g * (η c)⁻¹ * u * p = u * aux_sym_3042 K g * p := by
  obtain ⟨V, t, s⟩ := aux_decl_443 aux_sym_5655 D
  have h_step_24890 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have aux_sym_2847 := aux_sym_119 aux_sym_8116 he
  have aux_sym_1123 : aux_sym_9224 p := hp ▸ aux_sym_2847.map (algebraMap ℝ K)
  have G : ∀ g, aux_sym_9710 D g → aux_sym_3042 K g * p = p * aux_sym_3042 K g := fun g a => hp ▸ aux_decl_187 aux_sym_2 aux_sym_8116 el he K a
  have C : ∀ g, aux_sym_9710 D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * aux_sym_3042 K g * (η q)⁻¹ * p = p * (η q' * aux_sym_3042 K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, aux_lem_13236 (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine aux_sym_6162 el aux_sym_8248 fx t s aux_sym_2847 (aux_sym_5923 el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (aux_sym_4062 g *ᵥ c) * aux_sym_3042 K g * (η c)⁻¹) fun g a m =>
    ⟨aux_lem_16729 (aux_lem_16729 (h1 _ m).1 (aux_lem_20448 (algebraMap ℚ K) (aux_lem_7079 el a))) (aux_lem_19507 (h1 c h_step_24890).1), C g a c h_step_24890 _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := aux_sym_2 D
    rw [← MatrixSubmoduleNs20.aux_eq_lem_15695 aux_sym_8116 he i, ← aux_decl_76 he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, aux_sym_2847.aux_sym_1126 (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [aux_eq_lem_15563, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c h_step_24890 _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c h_step_24890 _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, aux_sym_995.conj aux_sym_1123 (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c h_step_24890 _ m]) ?_ (aux_sym_995.self aux_sym_1123 (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← alg_hom_eq_lem_121 (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c h_step_24890 _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def aux_sym_8690 : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def aux_sym_7762 : Ideal (aux_sym_8690 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def ringHomComplexDef_39 (i : ι) : aux_sym_8690 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (aux_sym_8690 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (aux_sym_7762 𝓕)
variable {𝓕} {n : ℕ}
theorem aux_decl_23 (A B : aux_sym_5046 n (aux_sym_8690 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (ringHomComplexDef_39 𝓕 i).mapMatrix A = (ringHomComplexDef_39 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → aux_sym_5046 n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : aux_sym_5046 n (aux_sym_8690 𝓕), ∀ i, (ringHomComplexDef_39 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem aux_decl_25 (A : aux_sym_5046 n (aux_sym_8690 𝓕)) : ∃ a, Tendsto (fun i => (ringHomComplexDef_39 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem aux_sym_625 (a : aux_sym_5046 n (aux_sym_8690 𝓕 ⧸ aux_sym_7762 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem aux_iff_lem_423 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : aux_sym_5046 D.n R) : aux_sym_10576 D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, aux_eq_lem_10227, ← aux_eq_lem_2050, aux_sym_9171]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem aux_lem_7250 (A : aux_sym_5046 D.n (aux_sym_8690 𝓕)) : aux_sym_10576 D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, aux_sym_10576 D.L ((ringHomComplexDef_39 𝓕 i).mapMatrix A) := by
  simp only [aux_iff_lem_423, aux_decl_23, eventually_all]
theorem eq_of_ring_hom_lem_161 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : aux_sym_5046 n ℚ) :
    f.mapMatrix (aux_sym_3042 R g) = aux_sym_3042 S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem aux_sym_8689 {M : ι → aux_sym_5046 n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : aux_sym_5046 n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_8248 : algHomDef_153) (aux_sym_5655 : F.AuxNs5713) : complexTendstoEventuallyDef := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have h_step_24890 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' h_step_47210 using fun q m => lift (aux_sym_8689 (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : aux_sym_5046 D.n (aux_sym_8690 𝓕), (∀ i, (ringHomComplexDef_39 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have aux_sym_1323 : ∀ g, aux_sym_3042 ℂ g = aux_decl_38 D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have aux_sym_7635 : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, aux_decl_23]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, h_step_47210 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := nhds_eq_of_alg_hom_lem aux_sym_2 aux_sym_8116 el fx aux_sym_8248 aux_sym_5655 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (aux_sym_7635 q m), (aux_lem_7250 _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, aux_decl_23]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (aux_sym_7635 q m), inv_eq_right_inv (aux_sym_7635 c h_step_24890), ← eq_of_ring_hom_lem_161 (mk 𝓕)]
      simp only [← map_mul, aux_decl_23]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', h_step_47210 q m, h_step_47210 c h_step_24890, e1, eq_of_ring_hom_lem_161, aux_sym_1323, k]
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_625 u⁻¹
  obtain ⟨u, rfl⟩ := aux_sym_625 u
  obtain ⟨a, ha⟩ := aux_decl_25 u
  obtain ⟨b, hb⟩ := aux_decl_25 v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← aux_sym_6589, ← map_mul, ← map_one (mk 𝓕).mapMatrix, aux_decl_23] at v0
  rw [← map_mul, ← map_mul, aux_decl_23] at aux_sym_8753
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, aux_decl_23] at aux_sym_10939
  have v1 := (aux_lem_7250 _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 aux_sym_8753 aux_sym_10939
  have aux_sym_5719 : ∀ g, aux_sym_9710 D g → U ∈ 𝓝[D.X] (aux_sym_4062 g *ᵥ c) → ∀ᶠ i in 𝓕, h (aux_sym_4062 g *ᵥ c) i * aux_decl_38 D g * (h c i)⁻¹ * (ringHomComplexDef_39 𝓕 i).mapMatrix u *
      e.map ofReal = (ringHomComplexDef_39 𝓕 i).mapMatrix u * aux_decl_38 D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (aux_sym_7635 c h_step_24890), ← eq_of_ring_hom_lem_161 (mk 𝓕)] at this
    simp only [← map_mul, aux_decl_23] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), h_step_47210 c h_step_24890, e1, eq_of_ring_hom_lem_161, aux_sym_1323] using this
  refine ⟨_, ?_, (v0.and (v1.and aux_sym_8753)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, aux_sym_5719⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) aux_sym_8753
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds aux_sym_10939
  obtain ⟨V, t, s⟩ := aux_decl_443 aux_sym_5655 D
  have aux_sym_2847 := aux_sym_119 aux_sym_8116 he
  have aux_sym_6438 : a * e.map ofReal = e.map ofReal := (aux_sym_8248 D V ℝ ℂ e t s aux_sym_2847.id (fun x => ⟨aux_sym_2847.l x, aux_sym_2847.r x, aux_sym_5923 el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((aux_sym_5248 D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (aux_sym_8689 (h1 c h_step_24890).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (aux_sym_5719 α k.1 (o x1))
      have g : aux_sym_3042 ℂ α * e.map ofReal = e.map ofReal * aux_sym_3042 ℂ α := aux_decl_187 aux_sym_2 aux_sym_8116 el he ℂ k.1
      show a * (e.map ofReal * aux_sym_3042 ℂ α) = e.map ofReal * aux_sym_3042 ℂ α * a
      rw [← g, mul_assoc, ← a2, aux_sym_1323, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, aux_sym_6438] at a3; exact sub_left_injective a3] at ha

end aux_sym_6671.aux_sym_2962.MatrixTraceNs8

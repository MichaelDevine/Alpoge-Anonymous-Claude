import Proofs.Matrix.MatrixSubmoduleLinearMapIff13
import Proofs.Matrix.MatrixSubmodule5
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix Module Complex aux_sym_6671.L aux_sym_6671.Lie

theorem aux_sym_7594 (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E' E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E' ≤ E) {n : ℕ} (hn : n * finrank ℚ E' ≤ finrank ℚ E)
    {T : Type} [Zero T] (f : Fin n → T) : ∃ t : (ℂ ≃+* ℂ) → T, (∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') ∧
      ∀ (σ : ℂ ≃+* ℂ) k, ∃ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ' a = σ a) ∧ t σ' = f k := by
  classical
  have : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have : NumberField E := ⟨⟩
  have : NumberField E' := ⟨⟩
  have : Nonempty (E' →+* ℂ) := ⟨E'.val.toRingHom⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := n)
    (fun x : E →+* ℂ => x.comp (IntermediateField.inclusion le).toRingHom)
    (by rwa [NumberField.Embeddings.card, NumberField.Embeddings.card, mul_comm])
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le (hy.trans_eq (Fintype.card_coe _).symm))
  choose τ hτ using fun k => H E.toSubfield (finBasis ℚ E).equivFun.injective.countable (x k).1
  obtain ⟨τ₀, h₀⟩ := H E'.toSubfield (finBasis ℚ E').equivFun.injective.countable y
  let R' : (ℂ ≃+* ℂ) → E' → ℂ := fun σ a => σ a
  let s : (E' → ℂ) → Fin n → ℂ ≃+* ℂ := fun u k => ((τ k).trans τ₀.symm).trans (Function.invFun R' u)
  refine ⟨fun σ => Function.extend (fun k (a : E) => s (R' σ) k a) f 0 fun a : E => σ a, fun σ σ' h => ?_, fun σ k => ?_⟩
  · simp only [show R' σ = R' σ' from funext fun a => h a (le a.2), show (fun a : E => σ a) = _ from funext fun a => h a a.2]
  · have e : R' (s (R' σ) k) = R' σ := funext fun a => by
      have : τ k a = τ₀ a := (hτ k ⟨a, le a.2⟩).trans ((RingHom.congr_fun (Finset.mem_filter.1 (x k).2).2 a).trans (h₀ a).symm)
      simp only [R', s, RingEquiv.trans_apply, this, RingEquiv.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := R') ⟨σ, rfl⟩) a
    refine ⟨s (R' σ) k, fun a h => congrFun e ⟨a, h⟩, ?_⟩
    simp only [e]
    refine Function.Injective.extend_apply (fun k k' h => x.injective (Subtype.ext (RingHom.ext fun a => ?_))) _ _ k
    exact (hτ k a).symm.trans ((τ₀.symm.injective (RingEquiv.injective _ (congrFun h a))).trans (hτ k' a))
theorem matrix_injective_lem_2 {n m : ℕ} {φ : Matrix (Fin n) (Fin m) ℤ} (h : φ.rank = m) :
    Function.Injective (φ.map (Int.cast : ℤ → ℚ)).mulVec := by
  have a := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← Matrix.rank, h, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at a
  have b : LinearIndependent ℤ φ.col := mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 a)
  have c := (linearIndependent_algebraMap_comp_iff (S := ℚ)).2 b
  rw [mulVec_injective_iff]
  exact c

variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {J : aux_sym_3583 n ℝ} {E E' : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} {μ ν ξ : Fin r → ℤ}
theorem of_matrix_lem_74 {φ : Matrix (Fin n) (Fin m) ℤ} (h : AuxNs79 L L' φ) : aux_sym_10518 L' L (φ.map (Int.cast : ℤ → ℚ)) := fun x => by
  have a : ∀ {k : ℕ} (M : MatrixSumStruct k) (v : aux_sym_3583 k ℤ), (ad M ℤ v).map (Int.castRingHom ℚ) = ad M ℚ (aux_sym_7755 v) := fun M v =>
    Matrix.ext fun i j => by
      simp only [ad, aux_sym_7755, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_id, eq_intCast, Int.cast_sum,
        Int.cast_mul]
  have t : ∀ i, φ.map (Int.cast : ℤ → ℚ) * ad L' ℚ (Pi.single i 1) =
      ad L ℚ (φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → ℚ) := fun i => by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) (h.2 (Pi.single i 1))
    simp only [Matrix.map_mul, a] at this
    rwa [show aux_sym_7755 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [aux_sym_7755, Pi.single_apply],
      show aux_sym_7755 (φ *ᵥ Pi.single i 1) = φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1 from funext fun j => by simp [aux_sym_7755]] at this
  rw [pi_eq_sum_univ' x]
  simp only [sum_eq_of_finset_lem_161, aux_sym_8511, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, t]
theorem aux_eq_lem_2568 (φ : Matrix (Fin n) (Fin m) ℤ) : aux_sym_833 φ = aux_sym_4062 (φ.map (Int.cast : ℤ → ℚ)) := Matrix.ext fun _ _ => by simp [aux_sym_833, aux_sym_4062]

theorem aux_lem_1788 : aux_sym_5425 A μ μ := ⟨0, .z, by simp⟩
theorem aux_lem_16493 (h : aux_sym_5425 A μ ν) : aux_sym_5425 A (-μ) (-ν) := by
  obtain ⟨v, h, rfl⟩ := h
  refine ⟨-v, ?_, by rw [mulVec_neg]; abel⟩
  induction h with
  | z => exact neg_zero (G := Fin r → ℤ).symm ▸ .z
  | s v i _ a =>
    convert aux_decl_482.s _ i a using 1
    rw [neg_add, ← Pi.single_neg, neg_vecMul]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
theorem aux_lem_14815 (h : aux_sym_5425 A μ ν) (h' : aux_sym_5425 A ν ξ) : aux_sym_5425 A μ ξ := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨w, h', rfl⟩ := h'
  refine ⟨v + w, ?_, by rw [mulVec_add]; abel⟩
  induction h' with
  | z => rwa [add_zero]
  | s w i _ a =>
    convert aux_decl_482.s _ i a using 1
    rw [add_assoc, add_vecMul, vecMul_transpose A v, sub_sub]
theorem box {U} (P : AuxNs2409 L J E A U) (a : J ∈ aux_sym_8060 L) (σ) : P.μ σ ∈ Set.Icc (-1 : Fin r → ℤ) 1 := by
  have : ∀ i, -1 ≤ P.μ σ i ∧ P.μ σ i ≤ 1 := fun i => by
    have e : ad L ℂ (aux_sym_135 J) *ᵥ _ = _ := P.aux_sym_4448 σ i
    have c := congrArg (· *ᵥ (σ ∘ P.e i)) (complex_eq_lem_155 a)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, e, mulVec_smul, smul_smul, ← neg_smul] at c
    have h := smul_left_injective ℂ (aux_sym_4373.aux_sym_82 P σ i) c
    generalize P.μ σ i = a at h
    have : ((a * (a - 1) * (a + 1) : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination I * h - (a : ℂ) ^ 3 * (I ^ 2 - 1) * I_sq - a * I_sq
    have := Int.cast_eq_zero.1 this
    simp only [mul_eq_zero] at this
    omega
  exact ⟨fun i => (this i).1, fun i => (this i).2⟩
theorem aux_sym_3119 (mv : auxDef_899) (P : AuxNs2409 L J E A ⊤) (j : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (F : P.aux_sym_142) {a : ℂ} (ha : a ∈ E)
    (a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0) (t : (ℂ ≃+* ℂ) → Fin r → ℤ) (ht : ∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') :
    ∃ J' ∈ aux_sym_94 L J, ∃ P' : AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧ ∀ σ, aux_sym_5425 A (P.μ σ) (P'.μ σ) ∧
      (0 < (σ a).im → aux_sym_5425 A (P.μ σ) (t σ) → P'.μ σ = t σ) := by
  classical
  let w := fun σ => if aux_sym_5425 A (P.μ σ) (t σ) then t σ else P.μ σ
  have aux_sym_3055 : ∀ σ, aux_sym_5425 A (P.μ σ) (w σ) := fun σ => by
    simp only [w]; split_ifs with h
    exacts [h, aux_lem_1788]
  have c := fun σ => aux_sym_4373.conj P σ (σ.trans starRingAut) fun _ _ => rfl
  have aux_sym_2416 : ∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = σ' a) → w σ = w σ' := fun σ σ' h => by
    simp only [w, ht σ σ' h, neg_inj.1 ((c σ).symm.trans (aux_sym_4373.conj P σ' _ fun a b => congrArg star (h a b)))]
  have q : ∀ σ, aux_sym_5425 A (P.μ σ) (if 0 < (σ a).im then w σ else -w (σ.trans starRingAut)) := fun σ => by
    split_ifs
    · exact aux_sym_3055 σ
    · have := aux_lem_16493 (aux_sym_3055 (σ.trans starRingAut))
      rwa [c, neg_neg] at this
  obtain ⟨J', b, P', f, e⟩ := mv _ L J j E r A P cm F _ q fun σ σ' h => by
    have i : (σ' a).im = -(σ a).im := by rw [h a ha]; rfl
    by_cases s : 0 < (σ a).im
    · rw [if_pos s, if_neg (by linarith), aux_sym_2416 _ σ fun x y => (congrArg star (h x y)).trans (star_star _)]
    · rw [if_neg s, if_pos (by have := lt_of_le_of_ne (not_lt.1 s) (a0 σ); linarith), neg_neg]
      exact aux_sym_2416 _ _ h
  exact ⟨J', b, P', f, fun σ => e ▸ ⟨q σ, fun x y => by simp only [w, if_pos x, if_pos y]⟩⟩
theorem aux_sym_5343 (mv : auxDef_899) (r : ℕ) : ∃ k : ℕ, ∀ {n} {L : MatrixSumStruct n} {J E E'} {A : Matrix (Fin r) (Fin r) ℤ} (P : AuxNs2409 L J E A ⊤),
    J ∈ aux_sym_8060 L → aux_sym_3590 E' → aux_sym_3590 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E → P.aux_sym_142 →
    (∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') → ∃ J' ∈ aux_sym_94 L J, ∃ P' : AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧
      ∀ σ, aux_sym_5425 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, f, -, hf⟩ := (Set.finite_Icc (-1 : Fin r → ℤ) 1).fin_param
  refine ⟨k, fun {n L J E E' A} P j aux_sym_8320 cm le hk F h => ?_⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := aux_sym_7594 (fun L c => (aux_sym_9078.F.aux_lem_3728 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := aux_sym_8320.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((aux_sym_8320.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := aux_sym_3119 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := aux_sym_3119 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf.ge ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', b, P', F', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [aux_sym_4373.conj P σ _ fun _ _ => rfl]; exact aux_lem_16493 w)
    exact ⟨σ'.trans starRingAut, by rw [aux_sym_4373.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
def auxDef_14120 {D : AuxStruct54} (P : AuxNs2409 D.L D.y₀ E A ⊤) (cm : aux_sym_3590 E) (t : P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, P.μ σ ≠ 0) : AuxStruct28 D E :=
  ⟨1, fun _ => r, fun _ => A, fun _ => ⊤, fun _ => P, cm, ⟨iSup_const, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => t⟩
theorem aux_sym_7533 (hc : aux_sym_8163) (ext : matrixSubmoduleDef_14) (mv : auxDef_899) (r : ℕ) : ∃ k : ℕ, ∀ {D : AuxStruct54} {E E'} {A : Matrix (Fin r) (Fin r) ℤ}
    (P : AuxNs2409 D.L D.y₀ E' A ⊤), aux_sym_3590 E' → aux_sym_3590 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E →
    ∃ (D' : AuxStruct54) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), AuxNs79 D'.L D.L φ ∧ aux_sym_10258 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      AuxNs781 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ∃ P' : AuxNs2409 D'.L D'.y₀ E A ⊤, P'.aux_sym_142 ∧
        ∀ σ, aux_sym_5425 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, hk⟩ := aux_sym_5343 mv r
  refine ⟨k, fun {D E E' A} P aux_sym_8320 cm le h => ?_⟩
  obtain ⟨n, L, φ, a, b, c, Q, F, e⟩ := ext _ _ _ D.mem _ _ _ P E aux_sym_8320 cm le
  obtain ⟨J', x, P', y⟩ := hk Q b aux_sym_8320 cm le h F fun σ σ' h => e ▸ neg_inj.1
    ((aux_sym_4373.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (aux_sym_4373.conj P σ' _ fun a b => congrArg star (h a b)))
  rw [e] at y
  refine ⟨⟨n, L, J', connectedComponentIn_subset _ _ x⟩, φ, a, of_matrix_lem_348 hc (of_matrix_lem_74 a) (matrix_injective_lem_2 a.1)
    (mem_connectedComponentIn D.mem) (aux_eq_lem_2568 φ ▸ b) (aux_eq_lem_2568 φ ▸ x), ⟨linear_map_lem_5 (of_matrix_lem_74 a), c.trans (Submodule.span_mono ?_)⟩, P', y⟩
  rintro _ ⟨ω, v, s, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem up (hc : aux_sym_8163) (ext : matrixSubmoduleDef_14) (mv : auxDef_899) : AuxStruct134 := by
  rintro D E' ⟨p⟩
  have i : ∀ j, AuxNs3201 D (p.U j) := fun j x y b => by
    refine Submodule.iSup_induction p.U (motive := fun x => ad D.L ℚ x *ᵥ y ∈ p.U j) (p.sum.1.ge trivial) (fun l x a => ?_)
      (by simp [aux_eq_zero_lem_1359]) fun x x' a a' => by simpa only [aux_sym_5935, add_mulVec] using add_mem a a'
    by_cases e : j = l
    · subst e; exact aux_sym_4373.aux_sym_60 (p.P j) x a y b
    · exact (aux_iff_lem_1823.1 (p.sum.2 j l e b) x a).symm ▸ zero_mem _
  choose W i' c using fun j => (i j).aux_sym_7045
  choose F ι π s e _ f _ g using fun j => (i j).aux_sym_10990 (i' j) (c j)
  choose Q q _ using fun j => aux_lem_410 (J' := (F j).y₀) (U' := ⊤) (p.P j) (s j).aux_sym_3763 (by rw [← e]; exact aux_lem_22351 (s j).aux_sym_3763 _)
    (fun l z => ((p.P j).mem l).1 (by
      rw [← aux_sym_4373.aux_sym_35 (p.P j) (β := ι j * π j) (fun x a => by rw [← mulVec_mulVec, f j x a]) l, eq_of_matrix_lem_643, ← mulVec_mulVec, z,
        mulVec_zero])) (eq_top_iff.2 fun x _ => ⟨_, g j x, (s j).aux_decl_151 x⟩)
  choose k hk using aux_sym_7533 hc ext mv
  refine ⟨∑ j, k (p.r j), fun E cm le h => aux_sym_8093 cm (fun j => (s j).hom (e j)) (fun j x => ⟨_, (s j).aux_decl_151 x⟩) (fun x a y _ => ?_)
    fun j => ?_⟩
  · have : ⨆ j, p.U j ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := iSup_le fun j u b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← f j u b, mulVec_mulVec, (s j).aux_sym_5436, a, aux_eq_zero_lem_1359, Matrix.mul_zero, zero_mulVec]
    rw [aux_eq_lem_10312, aux_eq_lem_11692, show ad D.L ℚ x = 0 from ext_of_mulVec_single fun l =>
      (LinearMap.mem_ker.1 (this (p.sum.1.ge trivial))).trans (zero_mulVec _).symm, show aux_sym_4062 0 = 0 from matrix_eq_zero_lem_18, zero_mulVec, neg_zero]
  · obtain ⟨D', φ, -, a, b, P', x, y⟩ := hk _ (Q j) p.cm cm le (le_trans (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := fun j => k (p.r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) h)
    obtain ⟨-, t1, t2, σ, aux_sym_9222⟩ := p.aux_sym_7902 j
    obtain ⟨σ', aux_sym_8421⟩ := (y σ).2 _ aux_lem_1788
    exact ⟨D', _, a, b, auxDef_14120 P' cm ⟨x, t1, t2, σ', by rwa [aux_sym_8421, q]⟩, fun _ σ ν w => (y σ).2 ν (aux_lem_14815 (y σ).1 w)⟩

theorem eq_of_matrix_lem_81 {s : ℕ} {B : Matrix (Fin s) (Fin s) ℤ} (h : Is A B) (b : B.IsSymm) : Aᵀ = A ∧ r = s := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨by simpa [IsSymm] using b.submatrix e, Fin.equiv_iff_eq.1 ⟨e⟩⟩
theorem aux_lem_22262 : auxDef_6091 := fun hc _ aux_sym_6069 ext aux_sym_10417 dec aux_sym_6786 aux_sym_7269 _ up D => by
  obtain ⟨m, F, π, a, b⟩ := dec D
  have one : ∀ j, ∃ G α z E, aux_sym_10258 (F j) G α z ∧ Nonempty (AuxStruct28 G E) := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := aux_sym_6069 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    obtain ⟨n, L, φ, e1, e2, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
    have aux_sym_9461 : J ≠ 0 := fun z => (a j).2.1 (aux_eq_zero_lem_225 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := aux_ne_zero_lem_798 P x' aux_sym_9461
    let G : AuxStruct54 := ⟨n, L, _, e2⟩
    have l : aux_sym_10258 (F j) G _ 0 := of_matrix_lem_348 hc (of_matrix_lem_74 e1) (matrix_injective_lem_2 e1.1) x (aux_eq_lem_2568 φ ▸ e2) (aux_eq_lem_2568 φ ▸ mem_connectedComponentIn e2)
    have t : Aᵀ = A ∧ 2 ≤ r → ∃ G α z E, aux_sym_10258 (F j) G α z ∧ Nonempty (AuxStruct28 G E) := fun t =>
      ⟨G, _, _, E, l, ⟨auxDef_14120 (D := G) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩⟩
    rcases aux_sym_10417 r A (Set.range P.μ) P.aux_sym_1814.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, s⟩ with h | h | h | h
    · obtain ⟨G', α, z, u, v⟩ := aux_sym_6786 G E r A Q cm f (fun z => s (funext fun i => by
        have := Q.aux_sym_4448 σ i
        rw [show aux_sym_135 (aux_sym_833 φ *ᵥ J) = 0 from funext fun k => ofReal_eq_zero.2 (congrFun z k), aux_sym_1028, aux_eq_zero_lem_1359, zero_mulVec, e] at this
        simpa using (smul_eq_zero.1 this.symm).resolve_right (aux_sym_4373.aux_sym_82 Q σ i))) (e ▸ h)
      exact ⟨G', _, _, E, aux_lem_29586 l u, v⟩
    · exact t ((eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
    · exact t ((eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega)
    · exact t ⟨(eq_of_matrix_lem_81 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  choose G α z E' l p using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := aux_exists_lem_358 G
  obtain ⟨γ, -, g⟩ := d.aux_sym_229 (fun j => (a j).2.2.1) b l
  classical
  obtain ⟨r, E, r1, r2, cm, sp, e⟩ := aux_sym_7269 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, q, w⟩ := aux_sym_8093 cm (fun j => (d.aux_sym_10448 j).hom (d.aux_sym_3129 j)) (fun j x => ⟨_, (d.aux_sym_10448 j).aux_decl_151 x⟩) (fun x h y _ => by
    rw [eq_of_sum_lem_25 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show aux_sym_8218 (0 : aux_sym_3583 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  refine ⟨D', _, _, _, aux_lem_29586 g x, ⟨y, E, q, w, r, r1, r2, fun ν n1 aux_sym_6544 f f1 f2 => sp ν n1 aux_sym_6544 f f1 (f2.trans
    (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ))))⟩, fun u _ => ?_⟩
  rw [add_zero, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_add, LinearMap.range_eq_map, aux_lem_7492]
  exact ⟨_, aux_lem_29828, rfl⟩
end aux_sym_6671.Top.U

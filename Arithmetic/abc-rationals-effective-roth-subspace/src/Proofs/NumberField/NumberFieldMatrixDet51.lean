import Proofs.NumberField.NumberFieldPlaceMatrixLe48
import Proofs.Matrix.MatrixFinsetSumEq6
import Proofs.NumberField.NumberFieldPlaceFinrank55
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix Height Height.AdmissibleAbsValues

section Admissible

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem i_sup_lem_3 {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [if_neg h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v aux_sym_6589 => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply aux_sym_6589
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, if_neg hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le

private theorem le_of_i_sup_lem_3 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → F} {X : ι'
    → F}
    (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (h_step_4221 : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) h_step_4221
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (i_sup_lem_3 hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (i_sup_lem_3 hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have h_step_37854 : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 h_step_37854
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring

theorem aux_eq_lem_2798 (n : ℕ) : mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have aux_sym_8036 : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F)
      t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq aux_sym_8036]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]

end Admissible

variable {K : Type} [Field K] [NumberField K]

theorem matrix_ne_zero_lem_12 {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : submoduleDef_34 L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = auxDef_4515 L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => auxDef_4515 L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => auxDef_4515 L J.1
  have hmem : ∀ z, z ∈ submoduleDef_34 L ω ↔
      ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ ω = 0 → auxDef_4515 L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have aux_sym_5181 : LinearMap.ker F.mulVecLin = submoduleDef_34 L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J aux_sym_5952
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, aux_sym_5952⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have h_step_41984 : Module.finrank K (submoduleDef_34 L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [aux_sym_5181, h_step_41984, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, h_step_12165, h_step_52664⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card h_step_52664
    rw [Subtype.range_coe, h_step_12165] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨h_step_52664, by rw [Subtype.range_coe, h_step_12165]; exact aux_sym_1391⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have aux_sym_6395 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have aux_sym_10077 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [aux_sym_10077, Equiv.apply_symm_apply] at h1
    have aux_sym_8036 : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, aux_sym_8036] using h1
  have h_step_20349 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [aux_sym_10077, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have aux_sym_10642 : v ≠ 0 := fun h => aux_sym_6395 (by rw [← h_step_20349, h, Pi.zero_apply])
  have h_step_144 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h_step_51284 : v ∈ submoduleDef_34 L ω := by
    rw [hmem]
    intro J aux_sym_5952
    apply h_step_144
    rw [h_step_12165]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, aux_sym_5952⟩⟩, rfl⟩
  rw [hR] at h_step_51284
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h_step_51284
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact aux_sym_10642 (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases aux_sym_5070 : e i with _ | ⟨r, hr⟩
    · exact absurd aux_sym_5070 hsome
    · obtain ⟨J, aux_sym_5952⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [aux_sym_5070]
      exact aux_sym_5952.symm

omit [NumberField K] in
theorem i_sup_prod_le_lem {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (auxDef_4515 L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (aux_decl_1017 n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (aux_decl_1017 n k I b).succ (by simp [M])
  have aux_sym_6395 : auxDef_4515 L J I = M.det := (Matrix.det_transpose _).symm
  rw [aux_sym_6395]
  rcases hC with rfl | ⟨rfl, aux_sym_6589⟩
  · have := aux_lem_17240 K v k M (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact aux_lem_29271 K v aux_sym_6589 k M _ hM

private theorem finrank_log_eq_lem_4 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    aux_decl_372 x = Real.log (mulHeight x) / Module.finrank ℚ K := by
  unfold aux_decl_372
  rw [aux_eq_lem_16117 hx]

private theorem aux_le_lem_3861 {n : ℕ} (l : Fin n → K) : 0 ≤ aux_sym_9179 l := by
  have aux_sym_8036 : (Fin.cons 1 l : Fin (n + 1) → K) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  unfold aux_sym_9179
  rw [finrank_log_eq_lem_4 aux_sym_8036]
  exact div_nonneg (Real.log_nonneg (one_le_mulHeight _)) (Nat.cast_nonneg _)

theorem aux_lem_2925 : numberFieldSubmoduleDef_6 := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := aux_sym_245 (auxDef_4436 T) with h_step_8456
  have aux_sym_11025 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have aux_sym_6640 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos aux_sym_11025
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_step_14704 : 0 ≤ aux_sym_2782 L := Real.iSup_nonneg fun r => aux_le_lem_3861 (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (aux_sym_2782 L + n) := by positivity
  unfold submoduleDef_2
  rw [← h_step_8456]
  by_cases hω : ω = 0
  · rw [hω]
    have h_step_6969 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (log_le_lem_465 le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [h_step_6969]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, h_step_37854, h_step_37372, hc0, hc⟩ := matrix_ne_zero_lem_12 hω hR
  choose J aux_sym_5952 using h_step_37372
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have aux_sym_10642 : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← aux_eq_lem_9599 hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have h_step_54353 : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have h_step_13585 : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have h_step_22194 : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (aux_sym_8644 aux_sym_2962 : ℝ), 1 ≤ aux_sym_8644 → 0 ≤ aux_sym_2962 →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (auxDef_4515 L J I) ≤
        aux_sym_8644 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ aux_sym_2962 * ∏ i, β i) →
      ⨆ j, w (v j) ≤ aux_sym_2962 * aux_sym_8644 ^ N * ⨆ I, w (X I) := by
    intro w aux_sym_8644 aux_sym_2962 h_step_47369 h_step_12645 hfw aux_sym_6395
    have h_step_8187 : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => aux_sym_8644 * ∏ a, ⨆ t, w (y (i, a) t)
    have h_step_10953 : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le h_step_47369
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => h_step_8187 (i, a)))
    have aux_sym_3145 : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (h_step_10953 i)
      · rw [map_one]; exact h_step_10953 i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply aux_sym_3145
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply aux_sym_3145
          rw [hi, h_step_37854]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (auxDef_4515 L (J i hi) j') := by rw [aux_sym_5952 i hi]
            _ ≤ aux_sym_8644 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = aux_sym_8644 * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have aux_sym_8200 : ∏ i, β i = aux_sym_8644 ^ N * ⨆ I, w (X I) := by
      rw [h_step_13585, Fintype.prod_prod_type]
      show ∏ i, (aux_sym_8644 * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_step_25019 : 0 ≤ aux_sym_2962 * aux_sym_8644 ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg h_step_12645 (pow_nonneg (zero_le_one.trans h_step_47369) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) h_step_25019
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← aux_sym_8200]
    exact aux_sym_6395 _ β (fun i => zero_le_one.trans (h_step_10953 i)) (hrows j)
  have hk! : (1 :
      ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 :
      ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^
      N) ^ totalWeight K * mulHeight X := by
    refine le_of_i_sup_lem_3 h_step_54353 hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => i_sup_prod_le_lem L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := aux_lem_17240 K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have h_step_36821 := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => i_sup_prod_le_lem L J I w _ (Or.inr ⟨rfl, h_step_36821⟩))
        fun P β _ hP => by rw [one_mul]; exact aux_lem_29271 K w h_step_36821 N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have aux_sym_5417 : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, h_step_22194, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have aux_sym_8175 : ∀ p, Real.log (mulHeight (y p)) = Module.finrank ℚ K * aux_sym_9179 (ℓ p.1 p.2) := by
    intro p
    have h := finrank_log_eq_lem_4 (hy0 p)
    have h2 : aux_sym_9179 (ℓ p.1 p.2) = aux_decl_372 (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, aux_sym_9179 (ℓ p.1 p.2) ≤ aux_sym_2782 L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have aux_sym_8036 : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : aux_sym_9179 (ℓ i a) = 0 := by
        simp only [ℓ, dif_pos hi]
        unfold aux_sym_9179
        rw [finrank_log_eq_lem_4 aux_sym_8036, aux_eq_lem_2798, Real.log_one, zero_div]
      rw [h0]
      exact h_step_14704
    · simp only [ℓ, dif_neg hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, aux_sym_9179 (ℓ p.1 p.2) ≤ (N * k : ℝ) * aux_sym_2782 L := by
    calc ∑ p : Fin N × Fin k, aux_sym_9179 (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, aux_sym_2782 L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * aux_sym_2782 L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [aux_sym_8175] at aux_sym_5417
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at aux_sym_5417
  have hfin := log_le_lem_695 aux_sym_6640 aux_sym_11025 hN1 hN2 h_step_14704
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [finrank_log_eq_lem_4 aux_sym_10642, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, aux_sym_5417]

end aux_sym_4781.AuxNs4098

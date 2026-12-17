import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Matrix.MatrixFinrankAlgHomEq
import Proofs.Measure.MeasureMatrixFilter

section

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : aux_sym_3844.{0} ℚ} {N : aux_sym_3844.{0} 𝔽}

private theorem matrix_eq_lem_199 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    aux_decl_46 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [aux_decl_46]
  · simp [aux_decl_46, h]

private theorem aux_lem_7946 {ι κ : Type} (f : κ → ι) :
    aux_decl_46 b (aux_sym_10991 𝔽 f) = aux_sym_10991 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [aux_decl_46, aux_sym_10991]
    · simp [aux_decl_46, aux_sym_10991, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [aux_decl_46, aux_sym_10991, h]

private theorem matrix_le_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : n => U).map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ AuxStruct26.Sub.aux_decl_151 fun _ :
        n => U := by
  rw [matrix_eq_lem_199]
  exact AuxNs6263.matrix_le_lem_32 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrix_le_lem_46 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem card_ne_zero_lem [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace AuxNs4089
variable (st : AuxNs4089 b M N) [Nonempty n]

omit [Nonempty n] in
private theorem aux_sym_10776 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrix_le_lem_46 S a)

include st in
private theorem aux_iff_lem_1596 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : aux_sym_3844.aux_sym_6360 (S ⊓ T) = aux_sym_3844.aux_sym_6360 S := by
    have e := congrArg aux_sym_3844.aux_sym_6360 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.aux_sym_6360, st.aux_sym_6360] at e
    exact mul_left_cancel₀ (card_ne_zero_lem (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (aux_sym_3844.aux_sym_4351 lt).ne
  · exact inf_eq_left.1 eq

private theorem aux_sym_8880 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.aux_iff_lem_1596.1 h.le) (st.aux_iff_lem_1596.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem aux_eq_lem_4908 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem aux_lem_9604 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = AuxStruct26.Sub.aux_decl_151 fun _ :
    n => U := by
  classical exact st.aux_sym_1139 _ (matrix_le_lem_29 U)

omit [Nonempty n] in
private theorem aux_lem_83 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.aux_sym_1139 _ fun a => ?_
  rw [← φ.aux_sym_2216]
  exact φ.mono (st.aux_sym_10776 S a)

private def aux_sym_383 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (AuxStruct26.Sub.aux_decl_151 fun _ : n => U)
  monotone' U V h := st.aux_iff_lem_1596.1 (by
    rw [st.aux_eq_lem_4908 (st.aux_lem_9604 U), st.aux_eq_lem_4908 (st.aux_lem_9604 V)]
    exact AuxStruct26.Sub.aux_le_lem_84 fun _ => h)

private theorem aux_eq_lem_3426 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.aux_sym_383 ι U) = AuxStruct26.Sub.aux_decl_151 fun _ : n => U :=
  st.aux_eq_lem_4908 (st.aux_lem_9604 U)

private def auxDef_2859 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem aux_eq_lem_7546 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.auxDef_2859 φ ι S) = φ.app _ (st.e ι S) :=
  st.aux_eq_lem_4908 (st.aux_lem_83 φ S)

private def aux_sym_166 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) : N.toAuxStruct26.Hom N.toAuxStruct26 where
  app ι _ :=
    { toFun := st.auxDef_2859 φ ι
      map_sup' := fun S T => st.aux_sym_8880 (by simp only [map_sup, aux_eq_lem_7546])
      map_inf' := fun S T => st.aux_sym_8880 (by simp only [map_inf, aux_eq_lem_7546])
      map_top' := st.aux_sym_8880 (by simp only [map_top, aux_eq_lem_7546])
      map_bot' := st.aux_sym_8880 (by simp only [map_bot, aux_eq_lem_7546]) }
  aux_sym_2216 t S := st.aux_sym_8880 (by
    show st.e _ (st.auxDef_2859 φ _ (S.map t)) = st.e _ ((st.auxDef_2859 φ _ S).map t)
    simp only [st.map, aux_eq_lem_7546, φ.aux_sym_2216])
  matrix_fld_24 t S := st.aux_sym_8880 (by
    show st.e _ (st.auxDef_2859 φ _ (S.aux_sym_254 t)) = st.e _ ((st.auxDef_2859 φ _ S).aux_sym_254 t)
    simp only [st.comap, aux_eq_lem_7546, φ.matrix_fld_24])

private theorem aux_eq_lem_16628 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.aux_sym_166 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.aux_eq_lem_7546 φ S

private def auxDef_139 {G : Type} [Group G] (a : AuxStruct26.AuxStruct247 G M.toAuxStruct26)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 ((a.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S) :
        aux_sym_3844.AuxStruct247 G N where
  hom g := st.aux_sym_166 (a.hom g)
  one ι _ S := st.aux_sym_8880 (by rw [aux_eq_lem_16628, a.one])
  mul g h ι _ S := st.aux_sym_8880 (by simp only [aux_eq_lem_16628, a.mul])
  aux_sym_6360 g ι _ S := mul_left_cancel₀ (card_ne_zero_lem (n := n))
      (by rw [← st.aux_sym_6360, ← st.aux_sym_6360, aux_eq_lem_16628, hlg])

private theorem aux_lem_14132 {ι : Type} [Fintype ι] (U : M.Sub ι) : aux_sym_3844.aux_sym_6360 (st.aux_sym_383 ι U) =
    aux_sym_3844.aux_sym_6360 U := by
  refine mul_left_cancel₀ (card_ne_zero_lem (n := n)) ?_
  rw [← st.aux_sym_6360, aux_eq_lem_3426, aux_sym_3844.sum_eq_lem_443]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem aux_eq_lem_16 {ι : Type} [Fintype ι] : st.aux_sym_383 ι ⊤ = ⊤ :=
  st.aux_sym_8880 (by rw [aux_eq_lem_3426, AuxStruct26.Sub.aux_eq_lem_347, map_top])

private theorem aux_eq_lem_3833 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.aux_sym_383 ι (U ⊓ V) = st.aux_sym_383 ι U ⊓ st.aux_sym_383 ι V :=
  st.aux_sym_8880 (by rw [map_inf (st.e ι), aux_eq_lem_3426, aux_eq_lem_3426, aux_eq_lem_3426]; exact AuxStruct26.Sub.aux_eq_lem_2226
                       (fun _ => U) fun _ => V)

private theorem aux_eq_lem_12092 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (AuxStruct26.Sub.aux_decl_151 fun i => st.aux_sym_383 Unit (U i)) = AuxStruct26.Sub.aux_decl_151 fun _ : n =>
        AuxStruct26.Sub.aux_decl_151 U := by
  rw [AuxStruct26.Sub.aux_eq_lem_78, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.aux_eq_lem_3426, aux_lem_7946]
  refine AuxStruct26.Sub.ext fun x => ?_
  simp only [AuxStruct26.Sub.eq_of_finset_lem_127, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46, Function.comp_apply]
  exact forall_comm

private theorem card_i_sup_of_matrix_lem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * aux_sym_3844.aux_sym_6360 (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (st.aux_sym_383 Unit (U i))) =
      aux_sym_3844.aux_sym_6360 (⨆ p : κ × n, AuxStruct26.Sub.aux_sym_139 (fun r => aux_decl_46 b v r p) (U p.1)) := by
  rw [aux_sym_3844.matrix_i_sup_lem, ← st.aux_sym_6360, st.map, st.aux_eq_lem_12092]
  exact congrArg aux_sym_3844.aux_sym_6360 (AuxNs6263.matrix_i_sup_lem_4 b v U)

private theorem aux_decl_333 (A : AuxStruct53 ℚ) (st : AuxNs4089 b A.M N) :
    A.AuxNs293 N (st.aux_sym_383 Unit) (st.auxDef_139 A.act A.fld_1840) where
  aux_sym_6360 := st.aux_lem_14132
  top := st.aux_eq_lem_16
  act g S := st.aux_sym_8880 (by
    show st.e _ ((st.aux_sym_166 (A.act.hom g)).app Unit (st.aux_sym_383 Unit S)) = _
    rw [aux_eq_lem_16628, aux_eq_lem_3426, aux_eq_lem_3426, AuxStruct26.Hom.aux_eq_lem_11568])
  pair _ _ _ _ a a' := by
    rw [← aux_eq_lem_3833, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, aux_lem_14132]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (card_ne_zero_lem (n := n)) (by
    rw [st.card_i_sup_of_matrix_lem_2, st.card_i_sup_of_matrix_lem_2]
    exact A.power c (aux_decl_46 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end AuxNs4089
end Stable

theorem aux_lem_22191 : numberFieldFinrankDef_26 := by
  intro aux_sym_940 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := aux_sym_940 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (AuxNs4089.aux_decl_333 A st).aux_decl_200
           st := st
           act := fun g _ _ S => st.aux_eq_lem_16628 (A.act.hom g) S
           ext := st.aux_sym_383
           aux_sym_2495 := fun _ _ U => st.aux_eq_lem_3426 U
           step := fun _ _ => rfl }⟩

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

universe u

section h_step_52552
variable {K G T : Type} [Field K] [CommRing G]

private theorem submodule_eq_of_ring_hom_finset_lem (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra aux_sym_8036
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 aux_sym_8036)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def matrixFinsetDef_9 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : aux_sym_3844.{u} K}

private theorem eq_of_matrix_ring_hom_lem_12 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (aux_sym_5944 : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (matrixFinsetDef_9 s R) = AuxStruct26.Sub.aux_decl_151 fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), aux_sym_47 M.W (R τ) x = fun k => aux_sym_47 M.W (matrixFinsetDef_9 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact AuxStruct26.Sub.aux_sym_46.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => AuxStruct26.Sub.aux_sym_206.1 (AuxStruct26.Sub.aux_sym_46.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        aux_sym_47 M.W (R τ) w = (if τ = σ then (1 : K) else 0) • aux_sym_47 M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, aux_sym_47 M.W (R τ) w = v τ • aux_sym_47 M.W (R τ) (z σ) := by
        intro v aux_sym_6589
        induction aux_sym_6589 using Submodule.span_induction with
        | mem v aux_sym_6589 =>
          obtain ⟨a, rfl⟩ := aux_sym_6589
          exact ⟨aux_sym_47 M.W (ρ a) (z σ), aux_sym_5944 a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← aux_sym_10662, hR, aux_eq_lem_12521]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ aux_sym_6589 hv' =>
          obtain ⟨w, hw, e⟩ := aux_sym_6589
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ aux_sym_6589 =>
          obtain ⟨w, hw, e⟩ := aux_sym_6589
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submodule_eq_of_ring_hom_finset_lem s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_le_of_matrix_ring_hom_lem (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (aux_sym_5944 : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (AuxStruct26.Sub.aux_decl_151 fun τ : s => Z'.map (R τ)) (AuxStruct26.Sub.aux_decl_151 fun τ : s => Z.map (R τ)) :=
        (AuxStruct318.sum_eq_lem_805 _ _ _).symm
    _ = M.rel (Z'.map (matrixFinsetDef_9 s R)) (Z.map (matrixFinsetDef_9 s R)) := by
        rw [eq_of_matrix_ring_hom_lem_12 s χ hχ R ρ hR hZ', eq_of_matrix_ring_hom_lem_12 s χ hχ R ρ hR aux_sym_5944]
    _ ≤ M.rel Z' Z := AuxStruct318.aux_le_lem_1306 _ _ _ _

end h_step_52552

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem matrix_eq_lem_177 {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    aux_decl_46 b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [aux_decl_46]
  · simp [aux_decl_46, h]

private theorem eq_of_matrix_lem_207 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : aux_sym_9362 L (s * t) = aux_sym_9362 L s * aux_sym_9362 L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem eq_of_matrix_lem_702 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    aux_decl_46 b (aux_sym_9362 𝔽 t) = aux_sym_9362 ℚ (matrixDef_199 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [aux_decl_46, matrixDef_199, aux_sym_9362, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem aux_eq_lem_6228 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrix_of_finrank_lem {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    aux_decl_46 b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        aux_sym_9362 ℚ (aux_decl_46 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrix_eq_lem_177, aux_sym_9362, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← aux_eq_lem_6228 hb]
    push_cast
    rfl
  · simp

private theorem matrix_finrank_lem_3 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    aux_decl_46 ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixDef_199 (Fin (finrank ℚ 𝔽)) t =
      matrixDef_199 (Fin (finrank ℚ 𝔽)) t * aux_decl_46 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrix_eq_lem_177, matrixDef_199, mul_comm]

private theorem aux_lem_11185 (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixDef_132 ω π κ * aux_sym_9362 (aux_sym_7243 π.1) (aux_decl_46 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.aux_sym_81 a • matrixDef_132 ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.aux_sym_81 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : aux_sym_7243 π.1) =
      π.aux_sym_81 a * π.aux_sym_81 (ω j) := by
    have h1 : ∀ j', π.aux_sym_81 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : aux_sym_7243 π.1) =
        π.aux_sym_81 ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixDef_132, matrix_eq_lem_177, aux_sym_9362, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixDef_132, matrix_eq_lem_177, aux_sym_9362, h]

private theorem finrank_of_matrix_lem (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    aux_sym_9362 (aux_sym_7243 π.1) t * matrixDef_132 ω π ι =
        matrixDef_132 ω π κ * aux_sym_9362 (aux_sym_7243 π.1) (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixDef_132, matrixDef_199, aux_sym_9362, mul_comm]

end Extension

section Stable
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω)

private theorem matrix_le_lem_24 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (aux_sym_9362 ℚ (aux_decl_46 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrix_of_finrank_lem E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact U.1.smul_mem _ hx

private theorem matrix_le_lem_35 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (aux_sym_9362 (aux_sym_7243 P) (aux_decl_46 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.aux_sym_8319 P _ _).1.trans ((A.red P).monotone (matrix_le_lem_24 E U a))

end Stable

theorem aux_lem_27080 : auxDef_11885 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (aux_sym_9362 𝔽 t)) =
      (E.st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, eq_of_matrix_lem_702]
  refine le_trans ?_ (A.aux_sym_8319 P (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* AuxNs265 P, E.aux_sym_27 ⟨P, τ⟩ (S.map (aux_sym_9362 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t)))).map
          (matrixDef_132 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [AuxNs3692.aux_sym_27, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* AuxNs265 P, (E.aux_sym_27 ⟨P, τ⟩ S).map (aux_sym_9362 _ t) =
      ((A.red P (E.st.e ι S)).map (aux_sym_9362 (aux_sym_7243 P) (matrixDef_199 (Fin (finrank ℚ 𝔽)) t))).map
          (matrixDef_132 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [AuxNs3692.aux_sym_27, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, finrank_of_matrix_lem]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t)))).map
      (aux_sym_9362 (aux_sym_7243 P) (aux_decl_46 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact matrix_le_lem_35 E P _ a
  have aux_sym_5944 : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (aux_sym_9362 (aux_sym_7243 P) (matrixDef_199 (Fin (finrank ℚ 𝔽)) t))).map
      (aux_sym_9362 (aux_sym_7243 P) (aux_decl_46 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (aux_sym_9362 (aux_sym_7243 P) (matrixDef_199 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_207, matrix_finrank_lem_3, eq_of_matrix_lem_207, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ (matrix_le_lem_35 E P S a)
  refine sum_le_of_matrix_ring_hom_lem s (fun τ => Pair.aux_sym_81 ⟨P, τ⟩) ?_ (fun τ => matrixDef_132 ω ⟨P, τ⟩ κ)
    (fun a => aux_sym_9362 (aux_sym_7243 P) (aux_decl_46 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => aux_lem_11185 ⟨P, τ⟩ a)
    aux_sym_5944 hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end aux_sym_5167.aux_sym_10058

end

end

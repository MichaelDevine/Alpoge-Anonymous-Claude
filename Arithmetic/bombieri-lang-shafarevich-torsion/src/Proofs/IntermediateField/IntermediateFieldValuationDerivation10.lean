import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank5
import Proofs.IntermediateField.IntermediateFieldMatrixDet5
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndepEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.aux_sym_7871
open IntermediateField Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)

section
open AuxNs5267.aux_sym_2504.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : aux_sym_2916 Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def submoduleDef_103 : Submodule k L where
  carrier := {g | algHomDef_37 k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (submoduleDef_60 D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (submoduleDef_60 D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem aux_iff_lem_998 : g ∈ submoduleDef_103 k μ t y ι m c b ↔ algHomDef_37 k μ t y ι m c b g := Iff.rfl

theorem of_derivation_alg_hom_lem_13 (aux_sym_7649 : aux_sym_9017.auxDef_12162) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (aux_sym_4960 : aux_sym_10109 k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (aux_sym_9569 : AuxNs216 ι) (aux_sym_1940 : AuxNs216 ι') (fg : AuxNs15 k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : algHomDef_37 k μ t y ι m c b g) : algHomDef_37 k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (aux_sym_1940.1.ge mem_top)
  have em := aux_sym_4960.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O aux_sym_9569
  have aux_sym_1143 : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [aux_sym_1143] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : AuxNs2909 (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (aux_sym_3341 O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 k L fg _ _ tb).1
  have := hD.aux_decl_321
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, aux_sym_7980 D' (fun a => α (u (ε.symm a))) = α (aux_sym_7980 D u) := by
    intro u
    have e1 : aux_sym_7980 (D' ∘ ε) (α.restrictScalars k ∘ u) = aux_sym_7980 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : aux_sym_7980 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := aux_lem_3629 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, eq_of_derivation_lem_281 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := aux_ne_zero_lem_662 (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, aux_sym_10896⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace aux_sym_10896 : a * (β ^ c * aux_sym_7980 D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := aux_sym_10896
  rw [em, ← map_pow α, ← map_mul α, ← aux_sym_10896]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact aux_le_lem_338 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (aux_le_lem_7029 (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule aux_sym_9017.AuxNs3217.aux_sym_852 in
theorem aux_sym_4358 (pow : aux_sym_9017.auxDef_12860) (aux_sym_4680 : aux_sym_9017.auxDef_8289) : aux_sym_9017.sumProdDef_18 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_24963 tb aux_sym_4243 aux_sym_3431 gt
  obtain ⟨W, hW⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨m, m1, c, l, b, E, V, F, aux_sym_3082, aux_sym_5432, aux_sym_6202, -, aux_sym_1573, hF, h⟩ := aux_sym_4680 Ω R τ κ t y D μ h_step_24963 tb aux_sym_4243 aux_sym_3431 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := aux_decl_33 aux_sym_3082
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => aux_sym_1573 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, aux_sym_6060, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := aux_lem_24147 h_step_24963
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R aux_sym_4243.fg aux_sym_3431 L (Fin n) ι hι
  have r2 : aux_sym_7723 aux_sym_7787 R := aux_lem_24147 (h_step_24963.trans aux_sym_4243.fg)
  have aux_sym_1252 : aux_sym_7723 aux_sym_7787 L := aux_lem_24147 (h_step_24963.trans fL)
  obtain ⟨e, aux_sym_801, e0⟩ := (Submodule.ne_bot_iff E).1 aux_sym_5432
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨aux_sym_5336, -, aux_sym_3657, aux_sym_9236⟩ := AuxNs5267.aux_sym_9203.aux_sym_6199 W hW Ω L
    have fr : ∃ᶠ p in aux_sym_8188, p % m = 1 := aux_sym_5528 m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := (fr.and_eventually (aux_sym_5336.and ((aux_sym_3657 _ (finite_singleton (∏ i, ι i e))).and
      ((aux_sym_9236 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (aux_lem_3165 aux_sym_6060)).1.and ((hW.mem R e).and ev))))).exists
    refine aux_sym_2364.2.2 ?_ (mem_span_singleton_self _)
    rw [aux_sym_838.1, image_singleton, span_singleton_le_iff_mem]
    have := aux_sym_8279 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 aux_sym_801 aux_sym_7726, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, aux_sym_3479, rfl⟩
    exact ⟨g, subset_span aux_sym_3479, rfl⟩
  obtain ⟨a, aux_sym_2996, a0⟩ := aux_sym_110 ψ ι (ind _ ψ li) (aux_sym_6202 aux_sym_801) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ aux_sym_2996).1, a0⟩


open AuxNs5267.aux_sym_9203.aux_sym_10644 in
theorem aux_lem_28696 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (aux_sym_7180 : aux_sym_9017.auxDef_12483) (aux_sym_4680 : aux_sym_9017.auxDef_8289) : aux_sym_9017.auxDef_10128 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_24963 tb hD aux_sym_3431 gt
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨m, m1, c, l, b, E, V, F, aux_sym_3082, e0, aux_sym_6202, top, aux_sym_1573, hF, hM⟩ := aux_sym_4680 Ω R τ κ t y D μ h_step_24963 tb hD aux_sym_3431 gt W hW
  have := aux_sym_7755 aux_sym_7787 Ω
  have : aux_sym_7723 aux_sym_7787 aux_sym_7787 := aux_lem_24147 (fg_top_iff.2 inferInstance)
  have := aux_lem_24147 h_step_24963
  have := aux_lem_24147 (h_step_24963.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := aux_sym_425 aux_sym_3082
  obtain ⟨U, hU, hm⟩ := aux_sym_3670 m m1
  replace hU : (U : Filter ℕ) ≤ aux_sym_8188 := hU
  obtain ⟨r, B, hB⟩ := submodule_lin_indep_mem_lem U (fun p => aux_sym_5292 (W Ω p)) fun p => aux_sym_27 (aux_sym_2058 (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (aux_sym_7136 hW Ω R), hU (aux_sym_1312 hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → aux_sym_7787), LinearIndependent aux_sym_7787 w ∧
      (∀ (s : Fin n → aux_sym_7787) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), auxDef_3532 aux_sym_7787 Ω R I fun _ _ _ _ _ ι =>
        algHomDef_37 aux_sym_7787 μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, aux_sym_10583.aux_sym_9734 (W aux_sym_7787 p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : aux_sym_5292 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          aux_sym_2058 (W Ω p) ∘ a = fun J => c * prodDef_49 (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, aux_sym_9569⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra aux_sym_7787 L := ((algebraMap Ω L).comp (algebraMap aux_sym_7787 Ω)).toAlgebra
    have : IsScalarTower aux_sym_7787 Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, h_step_53533, lL, -, mp⟩ := pow.2 Ω R hD.fg aux_sym_3431 L _ ι aux_sym_9569
    have := aux_lem_24147 (h_step_24963.trans fL)
    obtain ⟨M, aux_sym_6060, aux_sym_3479, sM⟩ := hM _ L ι aux_sym_9569
    obtain ⟨n, w, T, lw, hw, hT⟩ := aux_sym_302 hW hU ψ ι (lL _ ψ li) hF' hB aux_sym_6060 (fun g hg => eq_of_prod_lem ψ ι (aux_sym_3479 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' aux_sym_1940 => aux_iff_lem_998.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, sum_eq_lem_831]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding aux_sym_1940
    have g1 := of_derivation_alg_hom_lem_13 aux_sym_7649 gt ((Equiv.prodCongrRight π).trans e) α hα aux_sym_9569 aux_sym_1940 (h_step_24963.trans fL) (alg_hom_lem_93 tb (h_step_53533 κ y hD.tb)) (aux_sym_3479 _ ha).1
    rw [aux_eq_lem_7928] at g1
    simp only [hα] at g1
    exact aux_iff_lem_998.2 g1
  choose n w T lw aux_sym_10449 hT using all
  obtain ⟨T', n0, H⟩ := aux_sym_7180 W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, aux_sym_5952⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => aux_sym_5292 (W Ω p)) (O := fun p => W Ω p) (fun p => aux_sym_2058 (W Ω p))
    (fun p a z => (aux_iff_lem_892 a.2).1 ((aux_eq_lem_2952 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, aux_sym_538⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => aux_sym_5952 ((congrFun aux_sym_538 J₀).trans z)
  rw [aux_sym_538] at r1 r2
  have pr := fun N => aux_lem_538 u0 (s0 N) (r1 N)
  have h_step_54460 := aux_lem_150 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine aux_sym_5952 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, prodDef_49, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨aux_sym_6612, top'⟩ := aux_sym_6290 h_step_54460 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (aux_sym_6202 hg)
    refine submodule_sum_mem_lem_2 ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (aux_sym_1312 hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 aux_sym_1112
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg aux_sym_1112, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨aux_sym_6612, h_step_54460, top'⟩, fun i => aux_sym_1573 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, aux_sym_6713, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, aux_sym_6713, fun L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have g1 := aux_sym_10449 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι aux_sym_9569
  beta_reduce at g1
  rw [e, map_smul, matrix_det_eq_lem_91] at g1
  have e2 : aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [aux_sym_1028, map_sum, map_smul]
  show algHomDef_37 aux_sym_7787 μ t y ι m c b (g • aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem aux_lem_17472 : aux_sym_9017.auxDef_11038 := fun aux_sym_7649 _ pow _ aux_sym_7180 aux_sym_4680 => ⟨aux_lem_28696 aux_sym_7649 pow aux_sym_7180 aux_sym_4680, aux_sym_4358 pow aux_sym_4680⟩

end aux_sym_9017.aux_sym_7871

import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly68
import Proofs.MvPolynomial.MvpolyLocalRingPrime2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix34
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq6

set_option autoImplicit false
namespace aux_sym_9017.aux_sym_7871
open IntermediateField Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5267.aux_sym_9203.aux_sym_10644
open AuxNs5946 (aux_sym_7787)

theorem aux_lem_24147 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { aux_sym_7755 aux_sym_7787 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [aux_sym_9773 O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (aux_sym_5292 O) (aux_sym_4713 O' ∘ f))
include h
theorem aux_sym_5063 (a : ι → O) : aux_sym_4713 O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, aux_sym_2058 O (a i) • aux_sym_4713 O' (f i) :=
  (sum_eq_of_finset_lem_69 (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • aux_sym_4713 O' (f i)) (aux_eq_lem_2952 (a i)))
include l
theorem aux_sym_7160 {a : ι → K} (z : aux_sym_4713 O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (aux_eq_zero_lem_2051 n))).1 i
theorem eq_of_sum_lem_6 {a : ι → K} (z : aux_sym_4713 O' (∑ i, a i • f i) ≠ 0) : aux_sym_10583.aux_sym_9734 O a = 1 := by
  have m := aux_sym_7160 h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(sum_eq_of_finset_lem_69 (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(aux_iff_lem_892 (m i)).2 ((aux_le_lem_10472 O a i).trans_lt c), zero_smul]
end

theorem aux_sym_302 {W : aux_sym_7879 aux_sym_7787} (hW : aux_sym_22 W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ aux_sym_8188) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra aux_sym_7787 L] [IsScalarTower aux_sym_7787 Ω L] [aux_sym_7723 aux_sym_7787 aux_sym_7787] [aux_sym_7723 aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (aux_decl_220 fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → aux_sym_5292 (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ aux_sym_27 (aux_sym_2058 (W Ω p)) ψ (F p)) ∧ aux_sym_27 (aux_sym_2058 (W Ω p)) ψ (F p) ⊆ Submodule.span (aux_sym_5292 (W Ω p)) (range (B p)) ∧
      LinearIndependent (aux_sym_5292 (W Ω p)) (B p)) {M : Submodule aux_sym_7787 L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [aux_sym_9773 (W Ω p) (W L p)] (T : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = aux_sym_4713 _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ aux_sym_4713 (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → aux_sym_7787), LinearIndependent aux_sym_7787 w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ aux_sym_144 a = w i) ∧ ∀ᶠ p in U, aux_sym_10583.aux_sym_9734 (W aux_sym_7787 p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : aux_sym_5292 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ aux_sym_2058 (W Ω p) ∘ a = fun J => c * prodDef_49 (B p) J := by
  obtain ⟨n, w, lw, hw, aux_sym_2220⟩ := lin_indep_sum_eq_of_submodule_lem_2 li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → aux_sym_7787, aux_sym_10583.aux_sym_9734 (W aux_sym_7787 p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : aux_sym_5292 (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ aux_sym_2058 (W Ω p) ∘ a = fun J => c * prodDef_49 (B p) J := by
    filter_upwards [hF, hB, h, hU (aux_sym_7136 hW Ω L), hU (aux_sym_7136 hW aux_sym_7787 L), hU (aux_sym_1312 hW (aux_decl_220 fun i j => ι i (ψ j))),
      hU (aux_sym_1312 hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind aux_sym_7787 L _ _ lw)]
      with p hF hB h aux_sym_9003 aux_sym_6212 m1 aux_sym_1112 l1 aux_sym_1247
    obtain ⟨aux_sym_9003⟩ := aux_sym_9003
    obtain ⟨aux_sym_6212⟩ := aux_sym_6212
    obtain ⟨a, a', c, aux_sym_2996, z, e1, e2⟩ := aux_sym_4125 (aux_sym_2058 (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (aux_sym_4713 (W L p)) l1
      (fun a => by rw [aux_eq_lem_10329]; exact aux_sym_5063 m1 a) (fun a z => by rw [aux_eq_lem_10329] at z; exact aux_sym_7160 m1 l1 z) hM h
    obtain ⟨T, hT⟩ := aux_sym_2220 a aux_sym_2996
    refine ⟨T, eq_of_sum_lem_6 aux_sym_1112 aux_sym_1247 ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars aux_sym_7787) lw, hw, hT⟩

theorem aux_lem_15551 : aux_sym_9017.auxDef_2790 := by
  intro aux_sym_7649 _ pow aux_sym_7180 aux_sym_4680 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb hD aux_sym_3431 gt
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨m, m1, c, l, b, E, V, F, aux_sym_3082, e0, aux_sym_6202, top, -, hF, hM⟩ := aux_sym_4680 Ω R τ κ t y D h_step_24963 tb hD aux_sym_3431 gt W hW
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
        aux_sym_8606 aux_sym_7787 t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, aux_sym_10583.aux_sym_9734 (W aux_sym_7787 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' aux_sym_1940 => aux_iff_lem_545.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, sum_eq_lem_831]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding aux_sym_1940
    have g1 := aux_lem_30953 aux_sym_7649 (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (h_step_24963.trans fL) (alg_hom_lem_93 tb (h_step_53533 κ y hD.tb)) (aux_sym_3479 _ ha).1
    rw [aux_eq_lem_7928] at g1
    simp only [hα] at g1
    exact aux_iff_lem_545.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨aux_sym_6612, h_step_54460, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, aux_sym_6713, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, aux_sym_6713, fun L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have g1 := aux_sym_10449 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι aux_sym_9569
  beta_reduce at g1
  rw [e, map_smul, matrix_det_eq_lem_91] at g1
  have e2 : aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [aux_sym_1028, map_sum, map_smul]
  show aux_sym_8606 aux_sym_7787 t y ι m c b (g • aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end aux_sym_9017.aux_sym_7871

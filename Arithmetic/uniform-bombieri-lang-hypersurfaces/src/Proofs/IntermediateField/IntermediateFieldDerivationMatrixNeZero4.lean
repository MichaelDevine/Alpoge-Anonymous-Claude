import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.IntermediateField.IntermediateFieldMatrixDet5
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly59

set_option autoImplicit false
set_option linter.all false
namespace AuxNs2186.AuxNs5619.V
open IntermediateField Set Filter aux_sym_9017 aux_sym_9017.aux_sym_7871 AuxNs5267.aux_sym_2504.J AuxNs2028.AuxNs4716
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5267.aux_sym_9203.aux_sym_10644
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_216 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (aux_sym_7180 : aux_sym_9017.auxDef_12483) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R]
    [Algebra aux_sym_7787 R] [IsScalarTower aux_sym_7787 Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (h_step_24963 : AuxNs15 aux_sym_7787 Ω) (tb : IsTranscendenceBasis aux_sym_7787 t) (hD : AuxStruct153 y D)
    (aux_sym_3431 : AuxNs360 Ω R) {W : aux_sym_7879 aux_sym_7787} (hW : aux_sym_22 W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (aux_sym_3082 : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in aux_sym_8188, p % m = 1 → ∃ h ∈ F p, aux_sym_4713 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, aux_sym_4713 (W R p) g = aux_sym_4713 _ h * aux_sym_4713 _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule aux_sym_7787 L, M.FG ∧
      (∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in aux_sym_8188, p % m = 1 → AuxNs4273 W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ aux_sym_9017.aux_sym_251 Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        auxDef_3532 aux_sym_7787 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => aux_sym_8606 aux_sym_7787 t y ι m' c' b' (g • aux_sym_1028 ψ ι) := by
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
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → aux_sym_7787), LinearIndependent aux_sym_7787 w ∧
      (∀ (c : Fin n → aux_sym_7787) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), auxDef_3532 aux_sym_7787 Ω R I fun _ _ _ _ _ ι =>
        aux_sym_8606 aux_sym_7787 t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, aux_sym_10583.aux_sym_9734 (W aux_sym_7787 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' aux_sym_1940 => aux_iff_lem_545.1 ?_, hT⟩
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
  obtain ⟨r1, -⟩ := pass (κ := fun p => aux_sym_5292 (W Ω p)) (O := fun p => W Ω p) (fun p => aux_sym_2058 (W Ω p))
    (fun p a z => (aux_iff_lem_892 a.2).1 ((aux_eq_lem_2952 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, aux_sym_538⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => aux_sym_5952 ((congrFun aux_sym_538 J₀).trans z)
  rw [aux_sym_538] at r1
  have pr := fun N => aux_lem_538 u0 (s0 N) (r1 N)
  have h_step_54460 := aux_lem_150 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine aux_sym_5952 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, prodDef_49, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, h_step_8088, hc⟩ := aux_sym_376 (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := aux_sym_378 (Q := aux_sym_7787) (n := n) 1 (w 1)
  obtain ⟨a, a0, aux_sym_7014, aux_sym_619⟩ := sum_ne_zero_of_mvpoly_matrix_lem (κ := fun p => aux_sym_5292 (W Ω p)) (O := fun p => W Ω p) (fun p => aux_sym_2058 (W Ω p))
    (fun p a z => (aux_iff_lem_892 a.2).1 ((aux_eq_lem_2952 a).trans z)) (H Ω) (fun _ => ne_zero_of_lin_indep_lem_4) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun aux_sym_538 J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (aux_sym_7136 hW Ω R), hU (aux_sym_1312 hW ψ), hU (aux_sym_1312 hW φ), hU (aux_sym_1312 hW x₀), hU (hW.ind Ω R _ _ h_step_8088),
        hU (aux_sym_1312 hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 aux_sym_1112 aux_sym_9946 aux_sym_1247 aux_sym_3185
      obtain ⟨o⟩ := o
      have aux_sym_8362 : ∀ x y, c x y ∈ W Ω p := fun x y => aux_sym_3185 (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a aux_sym_10896 fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, aux_sym_8362 x y⟩, fun x => aux_sym_2058 _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (aux_sym_4713 (W R p)) (aux_sym_10896 none).symm).trans ((aux_sym_5063 m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • aux_sym_4713 (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have aux_sym_7858 : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (aux_sym_10896 (some i)) (aux_sym_10896 none))
        have aux_sym_7635 := (hF p _ (g1 i)).2
        have aux_sym_4725 := mul_mem (hF p _ h1).2 (aux_sym_9946 i)
        have aux_sym_755 := (co aux_sym_1112 aux_sym_1247 (aux_sym_7858 ▸ sub_mem aux_sym_7635 aux_sym_4725)).2 (by rw [aux_sym_7858, aux_eq_lem_5745 aux_sym_7635 aux_sym_4725, aux_eq_lem_8291 (hF p _ h1).2 (aux_sym_9946 i), g2, sub_self]) l
        rw [sum_eq_lem_433 _ fun x => mul_mem (a x.1 x.2).2 (aux_sym_8362 x (i, l))] at aux_sym_755
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) aux_sym_755
        exact ((aux_eq_lem_8291 (a x.1 x.2).2 (aux_sym_8362 x (i, l))).trans (congrArg₂ (· * ·) (aux_eq_lem_2952 (a x.1 x.2)) (aux_eq_lem_9865 (aux_sym_8362 x (i, l))))).symm
      · have aux_sym_7858 : ∀ J : Fin r → Fin ν, aux_sym_2058 (W Ω p) (u (J ∘ Prod.snd)) = d * aux_sym_3 (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [aux_sym_7858]
        exact eq_zero_of_submodule_lem_11 d (B p) (e := aux_sym_2058 (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (aux_sym_10896 o).symm ▸ fa o, rfl⟩) J₀ j)
  have aux_sym_5223 : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [aux_sym_7014, zero_smul]))
  have sp := fun o => submodule_sum_mem_lem_2 ψ u0 (e := fun j => a (o, j)) (aux_sym_619 o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, h_step_54460, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((aux_sym_5223 i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← aux_sym_5223]
      exact sp (some i)
  obtain ⟨g, aux_sym_6713, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, aux_sym_6713, fun L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have g1 := aux_sym_10449 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι aux_sym_9569
  beta_reduce at g1
  rw [e, map_smul, matrix_det_eq_lem_91] at g1
  have e2 : aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [aux_sym_1028, map_sum, map_smul]
  show aux_sym_8606 aux_sym_7787 t y ι m' c' b' (g • aux_sym_1028 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem aux_decl_305 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.AuxNs315 (D ∘ e) m g) : g ∈ aux_sym_4644 D m := aux_iff_lem_279.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = aux_sym_7980 D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end AuxNs2186.AuxNs5619.V

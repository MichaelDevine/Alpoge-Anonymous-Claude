import Proofs.MvPolynomial.MvpolyPolyLaurent5
import Proofs.Polynomial.PolyLaurentAlgHom3
import Proofs.MvPolynomial.MvpolyPolyLaurentMem

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209 AuxNs2916)
open AuxNs5282 (shift AuxNs3650)

variable {g n k d : ℕ}

private theorem eq_of_complex_lem_843 (aux_sym_3724 : subalgebraComplexFinsetDef) {M : aux_sym_126 ℂ g n} (hM : M.AuxNs91) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : AuxNs3673 k d n}
    (hu : complexDef_658 M a a' u) (aux_sym_6589 : complexDef_658 M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := aux_sym_3724 g n k d Unit ⊤ M.aux_sym_7455 (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 aux_sym_6589]

private theorem complex_continuous_mem_of_finset_lem (aux_sym_3724 : subalgebraComplexFinsetDef) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (aux_sym_8036 : O.Nonempty) {G : Finset ℕ} {M : ℂ → aux_sym_126 ℂ g n}
    (hM : ∀ s ∈ O, (M s).AuxNs91 ∧ (M s).aux_sym_7455 = G) (hc : ∀ q, ContinuousOn (fun s => (M s).aux_sym_201 q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → AuxNs3673 k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      complexDef_658 (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := aux_sym_8036
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → aux_sym_126 ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := aux_sym_3724 g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem of_complex_lem_750 (aux_sym_3724 : subalgebraComplexFinsetDef) {M : aux_sym_126 ℂ g n} (hM : M.AuxNs91) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → AuxNs3673 k d n}
    (aux_sym_6589 : ∀ l, complexDef_658 M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).aux_sym_8606) :
    {l | ¬(v l).aux_sym_8606}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := aux_sym_3724 g n k d ℂ P.range M.aux_sym_7455 (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (aux_sym_6589 l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have aux_sym_2439 : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot aux_sym_2439).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem eq_of_laurent_complex_lem_10 (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    aux_sym_42 p ((1 - l) • y + l • y') = (1 - l) * aux_sym_42 p y + l * aux_sym_42 p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [aux_sym_42, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem eq_of_complex_lem_326 (C : AuxStruct209 ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem eq_of_complex_lem_1087 {M : aux_sym_126 ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : AuxNs3673 k d n} (aux_sym_6589 : complexDef_658 M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : complexDef_658 M b b' v₀)
    (h₁ : complexDef_658 M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [aux_sym_6589.2 i, h₀.2 i, h₁.2 i, h', eq_of_complex_lem_326, eq_of_complex_lem_326, eq_of_laurent_complex_lem_10, eq_of_laurent_complex_lem_10]
  simp

private theorem continuous_of_complex_lem_39 {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → AuxNs3673 k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (aux_sym_6589 : ContinuousAt v x) : ContinuousAt (fun x => AuxNs3673.aux_sym_226 (κ x) (v x)) x :=
  (AuxNs5282.continuous_of_complex_lem_19 hκ aux_sym_6589.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 aux_sym_6589.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 aux_sym_6589.snd i).snd))

private theorem complex_of_laurent_alg_hom_lem_2 (cl : AuxNs5282.AuxNs2638) (tr : auxDef_181) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : aux_sym_126 ℂ g n} (hM : M.AuxNs91) (hM' : M'.AuxNs91) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.AuxNs199 M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : AuxNs3673 k d n}
    (hu : complexDef_658 M' (AuxNs5282.auxDef_13524 Φ μ k (shift M.toAuxStruct209 k a))
      (AuxNs5282.auxDef_13524 Φ μ (k + 1) (shift M.toAuxStruct209 (k + 1) a')) u) :
    complexDef_658 M a a' (u.aux_sym_226 ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, h_step_32964⟩ := cl.aux_lem_3381 hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.aux_lem_3381 hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', h_step_34247⟩ := AuxNs5282.complex_eq_of_laurent_alg_hom_lem cl hM'.1 h.1 h_step_32964
  obtain ⟨f', hf', aux_sym_2110⟩ := AuxNs5282.complex_eq_of_laurent_alg_hom_lem cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (AuxNs5282.auxDef_13524 Φ μ k (shift M.toAuxStruct209 k a))
    (AuxNs5282.auxDef_13524 Φ μ (k + 1) (shift M.toAuxStruct209 (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val h_step_34247
    simp only [AuxNs5282.laurentAlgHomSubalgebraDef_3, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val aux_sym_2110
    simp only [AuxNs5282.laurentAlgHomSubalgebraDef_3, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem aux_lem_31400 : auxDef_2592 := by
  intro E aux_sym_3724 tr ce g n k d N e M M' a a' y hg h_step_30106 hd hM hb h_step_52181 hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.fld_1119
  have aux_sym_8265 := E.aux_sym_4016
  have nm := E.aux_sym_2261
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have h_step_5761 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).AuxNs199 (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have h_step_41830 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).AuxNs2807 := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have h_step_18367 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' h_step_18367.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(AuxNs5282.AuxNs6060.iff_of_complex_lem cl aux_sym_8265 nm h_step_18367.1.1 hk hg' h_step_18367.2.1.1).1 h_step_18367.2.2.1.1.1,
        fun i j hij => h_step_18367.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [h_step_18367.2.1.2 i, h_step_18367.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have h_step_51707 : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_step_52181 i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_step_52181 i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have h_step_28198 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).AuxNs2807 ∧ Function.Injective fun i => w i s := by
    filter_upwards [aux_sym_398] with s hs
    exact ⟨h_step_41830 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, aux_sym_4296⟩ := ce g n k d M' r z w hg hr h_step_30106 hd hdiff hC' hb h_step_51707 h_step_28198
  obtain ⟨v, aux_sym_6589⟩ := complex_continuous_mem_of_finset_lem aux_sym_3724 hk hg' hd hO aux_sym_398.exists (M := M') (G := (M' 0).aux_sym_7455)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (AuxNs5282.continuous_of_laurent_alg_hom_lem (C := fun s => (M (s ^ N)).toAuxStruct209) hΦ (h_step_5761 e) a)
    (AuxNs5282.continuous_of_laurent_alg_hom_lem (C := fun s => (M (s ^ N)).toAuxStruct209) hΦ (h_step_5761 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).aux_sym_226 (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [aux_sym_398, aux_sym_4296] with s hs hcs
  obtain ⟨h_step_16954, h_step_52168, aux_sym_6395⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have h_step_18367 := hy (s ^ N)
  have h_step_53573 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have h_step_756 := fun l => (aux_sym_6589 s hs l).2
  have h₀ := h_step_756 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := h_step_756 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := eq_of_complex_lem_843 aux_sym_3724 h_step_53573 hk hg' hd h₁ h_step_16954
  have h_step_8519 : (v (s, 0)).aux_sym_226 (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine eq_of_complex_lem_843 aux_sym_3724 h_step_18367.1 hk hg' hd (complex_of_laurent_alg_hom_lem_2 cl tr hk hg' h_step_18367.1 h_step_53573 hIs ?_) h_step_18367.2.1
    rw [hμ]
    exact h₀
  have aux_sym_9897 : ∀ l, (((v (s, l)).aux_sym_226 (s ^ (-e))).AuxNs285 ↔ (v (s, l)).AuxNs285) ∧
      (((v (s, l)).aux_sym_226 (s ^ (-e))).aux_sym_8606 ↔ (v (s, l)).aux_sym_8606) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : AuxNs3673 k d n => x.2 i) h_step_8519
    simp only [AuxNs3673.aux_sym_226] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have aux_sym_7039 : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact eq_of_complex_lem_1087 l (h_step_756 l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra aux_sym_8036
    apply aux_sym_6395 i j aux_sym_8036
    rw [aux_sym_7039 l i, aux_sym_7039 l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have h_step_19553 : (v (s, 0)).aux_sym_8606 := (aux_sym_9897 0).2.1 (h_step_8519 ▸ h_step_18367.2.2.1)
  refine ⟨fun l => ⟨continuous_of_complex_lem_39 (κ := fun p => p.1 ^ (-e))
      (((h_step_5761 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (aux_sym_6589 s hs l).1,
    (aux_sym_9897 l).1.2 ⟨(AuxNs5282.AuxNs6060.iff_of_complex_lem cl aux_sym_8265 nm h_step_53573.1 hk hg' (h_step_756 l).1).2 (h_step_41830 s hs).1, hinj l⟩⟩,
    ?_, h_step_8519, by rw [← hv1], h_step_52168⟩
  exact (of_complex_lem_750 aux_sym_3724 h_step_53573 hk hg' hd (v := fun l => v (s, l)) h_step_756 h_step_19553).subset fun l hl h =>
    hl ((aux_sym_9897 l).2.2 h)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165

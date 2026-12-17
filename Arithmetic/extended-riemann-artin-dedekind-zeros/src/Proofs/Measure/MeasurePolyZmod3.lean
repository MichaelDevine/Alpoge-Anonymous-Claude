module
public import Proofs.Measure.MeasurePolyZmod6
public import Proofs.Measure.MeasurableMeasureMatrixEq4
public import Proofs.General.Nnreal44
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Measure.MeasureZmodPrime107

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219.MeasurePolyNs4

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem aux_lem_20954 {a b : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) : auxDef_3059 n (a + b) := by
  intro i
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_572, aux_sym_3384⟩ := ha i
  obtain ⟨aux_sym_9404, ⟨B, hB⟩, aux_sym_3338, aux_sym_10669⟩ := hb i
  refine ⟨fun m => (aux_sym_9440 m).add (aux_sym_9404 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aux_sym_572 m μ) (aux_sym_3338 m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, aux_sym_3384 m hm, aux_sym_10669 m hm]

theorem of_zmod_lem_236 {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : aux_sym_34 (fun ω => Z ω k) y) : aux_sym_34 Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem of_zmod_finset_lem_21 {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {a : aux_decl_584 r} (ha : auxDef_3059 n a) (s : Finset (Fin κ)) (w : AuxNs269) :
    AuxNs3134 (aux_sym_4518 s fun k => zmodDef_159 S n a (fun ω => Z ω k) w) := by
  refine aux_sym_34.aux_lem_32935 ?_ aux_sym_5944.1
  have key : ∀ l : List (Fin κ),
      aux_sym_34 Z ((l.map fun k => zmodDef_159 S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => aux_sym_9332 g
    | cons k l ih =>
      exact aux_sym_9833.Cone.aux_lem_26458 (of_zmod_lem_236 k (aux_lem_4526 S ha (aux_sym_10207.AuxNs214.AuxNs543.aux_lem_23252 aux_sym_5944 k) w)) ih
  exact key s.toList

theorem finset_eq_of_zmod_lem_6 {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a : aux_decl_584 r}
    (ha : auxDef_3059 n a) (k : Fin κ) (w : AuxNs269) :
    zmodFinsetDef_9 S n a Z w = zmodDef_159 S n a (fun ω => Z ω k) w ⊞₂
      aux_sym_4518 (Finset.univ.erase k) fun k' => zmodDef_159 S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, h_step_50765, hmem, -⟩ := AuxNs4908.eq_zero_of_zmod_lem_8 S aux_sym_5944 w
  unfold zmodFinsetDef_9
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_113 h_step_50765 (Finset.notMem_erase k _) fun i _ => hmem a ha i

end aux_sym_10207.Filter.AuxNs1219.MeasurePolyNs4

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem sum_le_of_zmod_lem_8 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : AuxNs269} (h_step_7003 : auxDef_9977 p f g e t)
    {σ : aux_decl_584 r} (hσ : auxDef_3059 n σ) (h_step_5365 : auxDef_13596 p σ)
    (y y₀ : Fin 3 → aux_decl_584 r) (hy : ∀ v, auxDef_3059 n (y v)) (aux_sym_8175 : ∀ v, AuxNs3837 p (y v))
    (hy₀ : ∀ v, auxDef_3059 n (y₀ v)) (h_step_29134 : ∀ v, AuxNs3837 p (y₀ v))
    (aux_sym_3898 : ∀ v, nnrealDef_23 p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - (aux_sym_6382 f g : ℝ) * primeFinsetSumDef_8 p n σ) ≤
      aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => zmodFinsetDef_9 S n (y (zmodDef_246 p x) + y₀ (zmodDef_246 p x)) Z (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
        (zmodFinsetDef_9 S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := h_step_7003
  obtain ⟨z, hz⟩ : ∃ z, z = aux_sym_312 p (zmodFinsetDef_21 p)
      (fun x => zmodFinsetDef_9 S n (y (zmodDef_246 p x) + y₀ (zmodDef_246 p x)) Z (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have h_step_17688 : ∀ v, auxDef_3059 n (y v + y₀ v) := fun v => MeasurePolyNs4.aux_lem_20954 (hy v) (hy₀ v)
  have h_step_8435 : ∀ k : Fin κ, ∑ v, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - (aux_sym_6382 f g : ℝ) * primeFinsetSumDef_8 p n σ ≤
      aux_sym_6129 z (zmodDef_159 S n σ (fun ω => Z ω k) t) := by
    intro k
    have h_step_45489 : AuxNs2909 fun ω => Z ω k := aux_sym_10207.AuxNs214.AuxNs543.aux_lem_23252 aux_sym_5944 k
    have key := sum_le_of_zmod_finset_lem_9 S hW hn h_step_45489 hσ h_step_5365 f g hfg hδ (zmodFinsetDef_21 p) (fun x => e (zmodDef_246 p x))
      (fun x hx hex => by
        have h := hfix (zmodDef_246 p x) hex
        rwa [AuxNs4908.eq_of_zmod_lem_4 hx] at h)
      (fun x => y (zmodDef_246 p x)) (fun x => y₀ (zmodDef_246 p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => h_step_29134 _) (fun x i l μ hμ _ => aux_sym_3898 (zmodDef_246 p x) i l μ hμ)
      (AuxNs4908.auxDef_10989 p) (AuxNs4908.auxDef_10989 p) AuxNs4908.eq_of_zmod_lem_61 AuxNs4908.eq_of_zmod_lem_61
      (fun _ _ => aux_sym_8175 _)
      (fun x => aux_sym_4518 (Finset.univ.erase k) fun k' =>
        zmodDef_159 S n (y (zmodDef_246 p x) + y₀ (zmodDef_246 p x)) (fun ω => Z ω k') (AuxNs4908.auxDef_10989 p x))
      (fun _ => MeasurePolyNs4.of_zmod_finset_lem_21 S aux_sym_5944 (h_step_17688 _) _ _) (some 0) t ht
    rw [AuxNs4908.sum_eq_lem_872 (fun v => primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply aux_eq_lem_16612
    intro x hx
    have hnx : AuxNs4908.auxDef_10989 p x = aux_sym_115 (zmodDef_246 p x) := by
      unfold AuxNs4908.auxDef_10989
      rw [if_pos hx]
    rw [hnx, MeasurePolyNs4.finset_eq_of_zmod_lem_6 S aux_sym_5944 (h_step_17688 _) k, aux_eq_lem_12746 S (hy _) (hy₀ _) h_step_45489]
  calc (κ : ℝ) * (∑ v, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - (aux_sym_6382 f g : ℝ) * primeFinsetSumDef_8 p n σ)
      = ∑ _k : Fin κ, (∑ v, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - (aux_sym_6382 f g : ℝ) * primeFinsetSumDef_8 p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, aux_sym_6129 z (zmodDef_159 S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => h_step_8435 k
    _ ≤ aux_sym_6129 z (zmodFinsetDef_9 S n σ Z t) := sum_lem_175 z Finset.univ fun k => zmodDef_159 S n σ (fun ω => Z ω k) t

end aux_sym_10207.Filter.AuxNs1219

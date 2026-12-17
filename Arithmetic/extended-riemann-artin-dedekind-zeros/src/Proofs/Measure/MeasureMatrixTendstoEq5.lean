module
public import Proofs.Measure.MeasureTendstoNhds11
import Proofs.Measure.MeasurableMeasureIntegral88
import Proofs.Matrix.MatrixSubmoduleEnnrealLe4
import Proofs.Measure.MeasureFilterEnnrealEq9
import Proofs.Measure.MeasureIntegralTendstoLe4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs640
open aux_sym_10020 aux_sym_1917 AuxStruct315

variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

theorem aux_eq_lem_6220 (k : ℕ) : (aux_sym_256 : aux_sym_1917 aux_sym_247).pull k = aux_sym_256 := by
  funext t
  simp only [aux_sym_1917.pull, aux_sym_1917.aux_sym_256, aux_sym_1917.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem aux_lem_9943 (hx : x.AuxNs423) (k : ℕ) : (x.pull k).AuxNs423 :=
  (aux_lem_27637 k hx hx.1.choose_spec).1

private theorem of_finset_lem_324 {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {y : aux_sym_1917 N}
    (h : y.AuxNs6217 I) : AuxNs6159 I y y := by
  simpa only [h.aux_sym_26] using (h.aux_lem_21446 le_rfl le_rfl).1

theorem aux_lem_15274 (h : x.AuxNs6217 I) : AuxNs6159 I x x := of_finset_lem_324 h

theorem tendsto_nhds_lem_166 (hx : x.AuxNs423) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendsto_nhds_lem_35 hx hx (aux_lem_15274 hI)).sqrt
  rw [← hI.norm_eq_lem_3, Real.sqrt_sq (aux_sym_1917.norm_le_lem_4 x)] at lim
  refine lim.congr fun k => ?_
  rw [← (aux_lem_27637 k hx hI).2.norm_eq_lem_3, Real.sqrt_sq (aux_sym_1917.norm_le_lem_4 _)]

theorem sum_le_of_matrix_lem_26 {M : aux_sym_3844.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v V)| ≤ ∑ i,
        aux_decl_247 (U i) (V i) := by
  have h1 := AuxNs1060.sum_le_of_matrix_lem_20 v U V
  have h2 := AuxNs1060.sum_le_of_matrix_lem_20 v V U
  have s : ∑ i, aux_decl_247 (U i) (V i) = ∑ i, AuxStruct315.rel (U i) (V i) + ∑ i, AuxStruct315.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => aux_eq_lem_3486 _ _
  have n1 : 0 ≤ ∑ i, AuxStruct315.rel (U i) (V i) := Finset.sum_nonneg fun i _ => aux_le_lem_9282 _ _
  have aux_sym_6544 : 0 ≤ ∑ i, AuxStruct315.rel (V i) (U i) := Finset.sum_nonneg fun i _ => aux_le_lem_9282 _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : AuxNs6375 auxDef_9505)

def filterDef_5 (x : aux_sym_1917 aux_sym_247) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_nhds_lem_97 (hx : x.AuxNs423) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (filterDef_5 m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.aux_lem_16156 hx))

theorem aux_eq_lem_16520 : filterDef_5 m aux_sym_256 = m.F aux_sym_256 := by
  simp only [filterDef_5, aux_eq_lem_6220]
  exact tendsto_const_nhds.limUnder_eq

private theorem norm_eq_lem_128 {y : aux_sym_1917 auxDef_9505} (hy : y.AuxNs423) (b : ℝ) :
    aux_sym_3844.aux_sym_6360 ((m.F y).step b) = auxDef_3573 y.norm b := by
  obtain ⟨J, aux_sym_5952⟩ := hy.1
  have h := m.normal J y y hy hy (of_finset_lem_324 aux_sym_5952) y.norm y.norm 0 aux_sym_5952.norm_eq_lem_3
    (by rw [← sq, aux_sym_5952.norm_eq_lem_3]) (by rw [aux_sym_5952.norm_eq_lem_3]; ring) b b
  rw [inf_idem] at h
  rw [h, prodDef_43, auxDef_3573]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem norm_lem_21 (hx : x.AuxNs423) (ne : x ≠ aux_sym_256) (b : ℝ) : val ((filterDef_5 m x).step b) =
    auxDef_3573 x.norm b := by
  have hm : aux_sym_127 (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.norm_iff_lem).1 h)
  refine aux_sym_6440.eq_of_tendsto_nhds_lem_4 hm (tendsto_nhds_lem_97 m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (continuous_lem_63 hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (continuous_lem_63 hd c).tendsto.comp
      ((tendsto_nhds_lem_166 hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (norm_eq_lem_128 m (aux_lem_9943 hx k) c).symm

structure aux_sym_49 (y : ℕ → aux_sym_1917 auxDef_9505) (x : aux_sym_1917 aux_sym_247) : Prop where
  chain : x.AuxNs423
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (filterDef_5 m x))
  zero : x = aux_sym_256 → ∀ k, y k = aux_sym_256

theorem aux_lem_10967 (hx : x.AuxNs423) : aux_sym_49 m (fun k => x.pull k) x :=
  ⟨hx, tendsto_nhds_lem_97 m hx, fun h k => by rw [h, aux_eq_lem_6220]⟩

variable {m} in
theorem aux_sym_49.tendsto_nhds_lem_300 {y : ℕ → aux_sym_1917 auxDef_9505} (h : aux_sym_49 m y x) (b : ℝ) :
    Tendsto (fun k => aux_decl_247 ((m.F (y k)).step b) ((filterDef_5 m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = aux_sym_1917.aux_sym_256
  · subst hz
    simp only [h.zero rfl, aux_eq_lem_16520, aux_sym_5233, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.norm_iff_lem).1 e)
  have hm : aux_sym_127 (m.M.Sub Unit) = 1 := m.mass
  refine aux_sym_6440.tendsto_nhds_of_continuous_lem_2 hm h.tendsto ?_
  have e : (fun c => val ((filterDef_5 m x).step c)) = fun c => auxDef_3573 x.norm c :=
    funext (norm_lem_21 m h.chain hz)
  rw [e]
  exact (continuous_lem_63 hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem aux_exists_lem_32 {κ : Type} [Finite κ] {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs423)
    {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : AuxNs4763 g) : ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505),
      (∀ k, AuxNs4763 (h k)) ∧ ∀ i,
          aux_sym_49 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := aux_lem_6477 x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.tendsto_nhds_exists_of_finset_lem (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).AuxNs423 := aux_lem_12115.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendsto_nhds_lem_97 m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).aux_lem_256 Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = aux_sym_256 := ((hx i).1.norm_iff_lem).1 (by
    rw [← (hx i).1.norm_eq_lem_67 ⟨I₀, hI₀⟩, e, norm_eq_zero_lem_5])
  simp only [this, aux_eq_lem_6220, aux_sym_10017]

theorem tendsto_nhds_of_matrix_lem_17 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → aux_sym_1917 aux_sym_247}
    {y : κ → ℕ → aux_sym_1917 auxDef_9505} (h : ∀ i, aux_sym_49 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_nhds_lem_300 (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (sum_le_of_matrix_lem_26 v _ _)) lim

theorem of_matrix_lem_345 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 aux_sym_247)
    (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 aux_sym_247)) (hx : ∀ i, (x i).AuxNs423) (hg : AuxNs4763 g) :
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := aux_exists_lem_32 m hx hg
  refine tendsto_nhds_unique (tendsto_nhds_of_matrix_lem_17 m v ap a) ?_
  refine (tendsto_nhds_of_matrix_lem_17 m v (fun i => aux_lem_10967 m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => aux_lem_9943 (hx i) k) (hh k)).symm

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (A A' B B' : L) :
    aux_decl_247 (A ⊓ B) (A' ⊓ B') ≤ aux_decl_247 A A' + aux_decl_247 B B' := by
  have e : aux_decl_247 (A' ⊓ B) (A' ⊓ B') ≤ aux_decl_247 B B' := by
    rw [inf_comm A', inf_comm A']
    exact aux_le_lem_9678 _ _ _
  linarith [aux_le_lem_7107 (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), aux_le_lem_9678 A A' B]

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (A A' B B' : L) :
    aux_decl_247 (A ⊔ B) (A' ⊔ B') ≤ aux_decl_247 A A' + aux_decl_247 B B' := by
  have e : aux_decl_247 (A' ⊔ B) (A' ⊔ B') ≤ aux_decl_247 B B' := by
    rw [sup_comm A', sup_comm A']
    exact aux_le_lem_9554 _ _ _
  linarith [aux_le_lem_7107 (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), aux_le_lem_9554 A A' B]

private theorem aux_le_lem_3476 {L : Type*} [Lattice L] [AuxStruct315 L] (A B : L) : |val A - val B| ≤
    aux_decl_247 A B := by
  rw [abs_sub_le_iff, aux_decl_247]
  constructor <;> linarith [aux_sym_5520 (le_sup_left : A ≤ A ⊔ B), aux_sym_5520 (le_sup_right : B ≤ A ⊔ B),
    aux_sym_5520 (inf_le_left : A ⊓ B ≤ A), aux_sym_5520 (inf_le_right : A ⊓ B ≤ B)]

private theorem tendsto_nhds_lem_287 {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem tendsto_nhds_lem_55 {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x : aux_sym_1917 aux_sym_247 // x.AuxNs423} × ℝ) ι) :
    Tendsto (fun k => aux_decl_247 (w.eval (M := m.M.toAuxStruct26) (auxDef_9356 aux_sym_1917.AuxNs423 fun x => m.F (x.pull k)))
      (w.eval (auxDef_9356 aux_sym_1917.AuxNs423 (filterDef_5 m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (aux_lem_10967 m p.1.2).tendsto_nhds_lem_300 p.2
  | bot ι => simp only [AuxNs5377.eval, aux_sym_5233, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact tendsto_nhds_lem_287 (fun _ => aux_le_lem_7355 _ _) (fun _ => aux_le_lem_6183 _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact tendsto_nhds_lem_287 (fun _ => aux_le_lem_7355 _ _) (fun _ => aux_le_lem_7228 _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun _ => aux_sym_3844.le_of_matrix_lem_186 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => aux_le_lem_7355 _ _) (fun _ => aux_sym_3844.le_of_matrix_lem_78 t _ _) ih

theorem tendsto_nhds_lem_47 {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x : aux_sym_1917 aux_sym_247 // x.AuxNs423} × ℝ) ι) :
    Tendsto (fun k => aux_sym_3844.aux_sym_6360 (M := m.M)
        (w.eval (auxDef_9356 aux_sym_1917.AuxNs423 fun x => m.F (x.pull k)))) atTop
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := m.M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs423 (filterDef_5 m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_4150]; exact aux_le_lem_3476 _ _)) (tendsto_nhds_lem_55 m w)

theorem norm_eq_of_finset_lem_2 {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x x' : aux_sym_1917 N}
    (hc : AuxNs6159 I x x') : x.norm ^ 2 = aux_sym_4755 I x x ∧ x.norm * (aux_sym_4755 I x x' / x.norm) =
        aux_sym_4755 I x x' ∧
      (aux_sym_4755 I x x' / x.norm) ^ 2 + √(aux_sym_4755 I x' x' - (aux_sym_4755 I x x' / x.norm) ^ 2) ^ 2 =
          aux_sym_4755 I x' x' := by
  have hA := hc.1.norm_eq_lem_3
  have hC := hc.2.1.norm_eq_lem_3
  rw [← Real.sqrt_sq (aux_sym_1917.norm_le_lem_4 x), hA]
  exact aux_eq_lem_8572 (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (aux_le_lem_9773 hc.1 hc.2.1)

theorem tendsto_nhds_lem_42 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (hc : AuxNs6159 I x x') :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (aux_sym_4755 I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = aux_sym_256 := (hx.1.norm_iff_lem).1 h0
    simp only [aux_eq_lem_6220, norm_eq_zero_lem_5, div_zero]
    exact tendsto_const_nhds
  · exact (tendsto_nhds_lem_35 hx hx' hc).div (tendsto_nhds_lem_166 hx) h0

private theorem tendsto_nhds_lem_24 {L : Type*} [Lattice L] [AuxStruct315 L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => aux_decl_247 (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => aux_decl_247 (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_nhds_lem_287 (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (aux_le_lem_3476 _ _)).trans
        (aux_le_lem_6183 _ _ _ _)) hU hV

theorem aux_lem_12817 : AuxNs1559 aux_sym_1917.AuxNs423 (filterDef_5 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := norm_eq_of_finset_lem_2 hc
  rw [← aux_eq_lem_11806, aux_eq_lem_11467 (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      prodDef_43 (x.pull k).norm (aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x'.pull k) (x'.pull k) -
          (aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := aux_lem_27550 k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := norm_eq_of_finset_lem_2 hk
    exact m.normal _ _ _ (aux_lem_9943 hx k) (aux_lem_9943 hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := tendsto_nhds_lem_42 hx hx' hc
  have hr' := ((tendsto_nhds_lem_35 hx' hx' (aux_lem_15274 hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : aux_sym_6440.aux_decl_825 (filterDef_5 m x) (filterDef_5 m x') = measureProdDef x.norm (aux_sym_4755 I x x' / x.norm)
      √(aux_sym_4755 I x' x' - (aux_sym_4755 I x x' / x.norm) ^ 2) := by
    refine eq_of_measure_integral_lem (fun k => measureProdDef _ _ _) (fun a b => ?_)
      (fun f hf aux_sym_2926 => integral_tendsto_of_continuous_lem_3 (tendsto_nhds_lem_166 hx) hq' hr' hf aux_sym_2926)
    simp only [aux_sym_6440.aux_eq_lem_1601, aux_eq_lem_11806, ← corner]
    exact tendsto_nhds_lem_24 ((aux_lem_10967 m hx).tendsto_nhds_lem_300 a) ((aux_lem_10967 m hx').tendsto_nhds_lem_300 b)
  rw [← law, aux_sym_6440.aux_eq_lem_1601]
  rfl

theorem eq_of_finset_lem_53 (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs423) (hx' : x'.AuxNs423)
    (on : x.AuxNs6217 I)
    (aux_sym_10396 : x'.AuxNs6217 I') (hd : Disjoint I I') : filterDef_5 m (x.add x') = filterDef_5 m x ⊞₂ filterDef_5 m x' := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_97 m (aux_lem_12115.add hx hx' on aux_sym_10396 hd)) ?_
  refine ((aux_sym_10020.continuous_lem_69.tendsto _).comp
      ((tendsto_nhds_lem_97 m hx).prodMk_nhds (tendsto_nhds_lem_97 m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := aux_lem_27637 k hx on
  obtain ⟨c', o'⟩ := aux_lem_27637 k hx' aux_sym_10396
  rw [Function.comp_apply, aux_eq_lem_4721, m.add _ _ _ _ c c' o o' (aux_lem_10696 k hd k)]

theorem aux_lem_26551 : AuxNs2568 aux_sym_1917.AuxNs423 (filterDef_5 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := eval_eq_of_finset_lem_5 hS
  obtain ⟨w', rfl, hw'⟩ := eval_eq_of_finset_lem_5 hT
  obtain ⟨v, aux_sym_6589⟩ := AuxNs5377.aux_eq_lem_6824.{0} w w'
  have lim := tendsto_nhds_lem_47 m v
  simp only [aux_sym_6589] at lim
  refine tendsto_nhds_unique lim (((tendsto_nhds_lem_47 m w).mul (tendsto_nhds_lem_47 m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset aux_sym_247} (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs423 → x.AuxNs6217 J →
      (m.F (x.pull k)).step a ∈ finsetDef_67 aux_sym_1917.AuxNs423 m.F (aux_sym_247.aux_decl_424 k J) := fun x a hx on =>
    ⟨x.pull k, a, aux_lem_9943 hx k, (aux_lem_27637 k hx on).2, rfl⟩
  exact (m.prod _ _ (aux_lem_10696 k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end aux_sym_4249.AuxNs640

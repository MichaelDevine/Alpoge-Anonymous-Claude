import Proofs.WittVector.WittMatrixZmod21
import Proofs.WittVector.WittMatrixRingHomEq
import Proofs.WittVector.WittMatrixAlgHom
import Proofs.WittVector.WittMatrixRingHom2
import Proofs.WittVector.MeasureWittMatrixLe2
import Proofs.WittVector.WittMatrixDet18
import Proofs.Topology.ZmodPrimeFilter
import Proofs.Metric.ZmodPrimeDistEq

namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058

theorem aux_lem_8737 : auxDef_1396 :=
  aux_lem_25696 aux_lem_19331 aux_lem_4432 aux_lem_8816 aux_lem_21548
      aux_lem_23246
    aux_lem_7692

end aux_sym_5167.aux_sym_10058.AuxNs4129

namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_21881 : auxDef_5183 :=
  AuxNs4129.AuxStruct209.aux_lem_22797 AuxNs4129.AuxStruct209.aux_lem_23489 AuxNs4129.AuxStruct209.aux_lem_6077
      AuxNs4129.AuxStruct209.aux_lem_12717
    AuxNs4129.AuxStruct209.aux_lem_6135 AuxNs4129.AuxStruct209.aux_lem_17575

end aux_sym_5167.aux_sym_10058

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17 Core)

namespace AuxNs1988
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W) {n : ℕ}

theorem aux_lem_22543 : aux_sym_3844.AuxNs2400 c.φ := c.aux_sym_6360

theorem aux_eq_lem_12110 (N : AuxNs5727 c.W'.M) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (x : c.W'.M.F) :
    c.aux_decl_62 (auxDef_4375 (N.tor p D t) • x) = auxDef_4375 ((N.map (aux_lem_22543 c)).tor p D t) • c.aux_decl_62 x := by
  rw [← N.aux_eq_lem_6581 (aux_lem_22543 c)]
  exact aux_eq_lem_3124 (aux_lem_22543 c) _ x

theorem aux_iff_lem_1758 {x y : c.W'.M.F} {δ : ℝ} : aux_sym_7087 (c.aux_decl_62 x) (c.aux_decl_62 y) δ ↔ aux_sym_7087 x y δ :=
  aux_iff_lem_240 (aux_lem_22543 c)

theorem aux_lem_4074 (N : AuxNs5727 c.W'.M) {x : c.W'.M.F} (h : N.AuxNs5301 x) :
    (N.map (aux_lem_22543 c)).AuxNs5301 (c.aux_decl_62 x) :=
  (aux_sym_1256.aux_lem_13510 c.φ ((aux_lem_22543 c) Unit)).2 h

theorem of_zmod_lem_231 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {l : A} {N : AuxNs5727 c.W'.M} (h : matrixZmodDef_40 ζ ξ Z l N) :
    matrixZmodDef_40 (auxDef_12132 c ζ) (fun Z w a => c.aux_decl_62 (ξ Z w a)) Z l (N.map (aux_lem_22543 c)) := by
  refine ⟨fun a => aux_lem_4074 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← aux_eq_lem_12110]
  exact (aux_iff_lem_1758 c).2 hD

variable [NeZero p]

theorem aux_lem_28206 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} (h : MatrixZmodSumStruct ζ ξ) :
    MatrixZmodSumStruct (auxDef_12132 c ζ) fun Z w a => c.aux_decl_62 (ξ Z w a) where
  base E a hE := congrArg c.aux_decl_62 (h.base E a hE)
  pull Z L w a aux_sym_5944 hL hw := congrArg c.aux_decl_62 (h.pull Z L w a aux_sym_5944 hL hw)
  aux_sym_2144 Z w a g aux_sym_5944 hw := (c.aux_sym_5140 g _).symm.trans (congrArg c.aux_decl_62 (h.aux_sym_2144 Z w a g aux_sym_5944 hw))
  congr Z w w' a aux_sym_5944 hw hd := congrArg c.aux_decl_62 (h.congr Z w w' a aux_sym_5944 hw hd)
  aux_sym_2624 Z l aux_sym_5944 := by
    obtain ⟨_, hN⟩ := h.aux_sym_2624 Z l aux_sym_5944
    exact ⟨_, of_zmod_lem_231 c hN⟩
  aux_sym_2695 := by
    intro _ B _ _ _ _ Z Z' aux_sym_5944 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.aux_sym_2695 (B := B) Z Z' aux_sym_5944 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, of_zmod_lem_231 c k, of_zmod_lem_231 c k'⟩
  aux_sym_4519 E a α γ i χ ne hE hl := congrArg c.aux_decl_62 (h.aux_sym_4519 E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem aux_eq_lem_12105 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom c.W'.M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 φ)
    (x : Ω.F) :
    aux_sym_3844.aux_decl_926 (c.φ.comp φ) (h.comp (aux_lem_22543 c) Unit) x = c.aux_decl_62 (aux_sym_3844.aux_decl_926 φ (h Unit) x) :=
        aux_sym_6440.ext rfl

def zmodDef_236 {ζ : AuxNs5297 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}
    (b : AuxNs338 ζ κ j E) : AuxNs338 (auxDef_12132 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  aux_sym_6360 β := (b.aux_sym_6360 β).comp (aux_lem_22543 c)
  aux_sym_8686 β β' N N' ne hN hN' := by
    rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), aux_eq_lem_12105 c (b.aux_sym_6360 β'), (c.aux_eq_lem_14581 _ _).1,
        b.aux_sym_8686 β β' N N' ne hN hN']
  zmod_fld_4 β y i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.zmod_fld_4 β y i hi]; rfl
  aux_sym_10197 β i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.aux_sym_10197 β i hi]; rfl

theorem aux_lem_25845 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} {κ : ℝ}
    (h : wittZmodEventuallyDef ζ ξ κ) :
    wittZmodEventuallyDef (auxDef_12132 c ζ) (fun Z w a => c.aux_decl_62 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨zmodDef_236 c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (aux_iff_lem_240 (aux_lem_22543 c)).2 (hD x hx)
  rw [aux_eq_lem_3124 (aux_lem_22543 c), eq_of_witt_lem_18 _ _ (aux_lem_22543 c)] at key
  exact key

end AuxNs1988

theorem aux_lem_4874 : AuxNs1988 := fun _ _ _ _ c _ _ _ _ =>
  ⟨AuxNs1988.aux_lem_28206 c, AuxNs1988.aux_lem_25845 c⟩

end aux_sym_5167.aux_sym_10058

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_1256

private def aux_sym_8097 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    {n : ℕ} {η l : ℝ}
    (T : AuxNs218 D n η l) (h : aux_sym_1256.aux_sym_5591 p η l) : AuxStruct14 W n l η where
  G := T.G
  q := T.q
  f := T.f
  aux_sym_478 E _ := T.aux_sym_478 E
  aux_sym_10068 := T.aux_sym_10068
  fld_1174 j hj := T.aux_sym_5971 j j le_rfl hj
  fld_879 j hj E hE := by simpa using T.aux_sym_2542 j hj (-1) E hE
  zmod_fld_2 j hj E E' _ _ := T.zmod_fld_2 j hj E E'
  aux_sym_5971 := T.aux_sym_9613
  fld_2418 j hj E hE := ⟨(T.aux_sym_3703 j hj E hE).2, aux_sym_5838.of_zmod_lem_108 T (by linarith [h.aux_sym_9678]) hj hE⟩
  aux_sym_2680 j hj α hα := by
    simpa only [aux_sym_5838.eq_of_zmod_lem_228 _ _ hα.1] using (T.aux_sym_2680 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  aux_sym_1350 j hj α hα := by
    simpa only [aux_sym_5838.eq_of_zmod_lem_228 _ _ hα.1] using (T.aux_sym_2680 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  aux_sym_8891 _ hj _ hα _ hE := aux_sym_5838.aux_sym_8891 T hj h hα hE
  fld_474 := T.fld_474
  aux_sym_2672 := T.aux_sym_2672
  fld_686 := T.fld_686
  aux_sym_7143 := T.aux_sym_7143
  aux_sym_1246 := T.aux_sym_3726
  log_fld_37 := T.log_fld_37
  fld_1160 j hj E₁ E₂ hE := (T.aux_sym_11003 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  fld_430 j hj _ _ _ _ hE hs := aux_sym_5838.AuxNs2008.eq_of_zmod_lem_257 (y := aux_sym_6687.mul (aux_sym_5292 η l) (T.G j))
      (T.fld_2596 j hj) hE hs
  aux_sym_10704 _ hj _ hr _ _ hE := aux_sym_5838.aux_sym_10704 T hj hE h.aux_sym_9678 hr
  nnreal_fld_2 j hj ρ hρ E hE := ⟨(T.aux_sym_9367 j hj ρ hρ).1.aux_sym_3123 E hE,
      (T.aux_sym_9367 j hj ρ hρ).2 E hE⟩
  nnreal_fld_7 j hj ϱ h_step_2350 E E' hE := by
    have line : aux_sym_1256.aux_decl_292 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [aux_sym_1256.aux_decl_292, Int.cast_natCast]
    exact line ▸ T.zmod_nnreal_fld j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_step_2350) E E' hE
  aux_sym_10021 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := aux_sym_5838.aux_sym_10021 T hj hE hk hc h hα hα₁ s
  aux_sym_10245 _ hj _ _ s _ _ hk hc hE := aux_sym_5838.aux_sym_10245 T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def aux_sym_7302 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, aux_sym_3054 η l

private theorem aux_lem_23301 : IsOpen (aux_sym_7302 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem aux_subset_lem_109 (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) : aux_sym_7302 η Λ ⊆ aux_decl_165 p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem aux_lt_lem_591 (h : AuxNs4970.AuxNs5211 p η Λ) (aux_sym_8036 : Λ.Nonempty) : 0 < finsetSumDef_40 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) aux_sym_8036
  obtain ⟨-, aux_sym_5940, aux_sym_2271, aux_sym_1247, -⟩ := h.par l hl
  have aux_sym_10720 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have aux_sym_4443 : lo η l < aux_sym_231 η l := by rw [lo, aux_sym_231]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem of_nnreal_lem_20 (h : AuxNs4970.AuxNs5211 p η Λ) (aux_sym_8036 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) : AuxNs149 p (aux_sym_9676 (aux_sym_7302 η Λ)) lam where
  pf := of_measurable_lem_2 aux_lem_23301.measurableSet (aux_subset_lem_109 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_step_19986, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_step_19986))
  pos := (card_i_union_le_of_finset_lem h hl).1 ▸ aux_lt_lem_591 h aux_sym_8036

omit [NeZero p] in
private theorem aux_eq_lem_6204 (h : AuxNs4970.AuxNs5211 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) :
    integralPrimeNnrealDef p (aux_sym_9676 (aux_sym_7302 η Λ)) (aux_sym_9676 (aux_sym_7302 η Λ)) = finsetSumDef_40 η Λ ∧ integralPrimeNnrealDef_3 p (aux_sym_9676 (aux_sym_7302 η Λ)) = finsetSumDef_33 η Λ :=
  ⟨(card_i_union_le_of_finset_lem h hl).1, (card_i_union_le_of_finset_lem h hl).2.1⟩

open Classical in
private theorem dist_card_le_of_zmod_lem_4 [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) (h : AuxNs4970.AuxNs5211 p η Λ)
    (L : ∀ l : Λ, AuxNs896 D η l) (𝒥 : AuxNs1114 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) {lam : ℝ≥0} (ok : AuxNs149 p (aux_sym_9676 (aux_sym_7302 η Λ)) lam)
    (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : AuxNs2909 (fun ω α => E α ω)) :
    dist (S.aux_sym_113 (aux_sym_9676 (aux_sym_7302 η Λ)) n E a) (AuxNs1028.aux_sym_2084 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * aux_sym_197 η)) := by
  obtain ⟨-, -, aux_sym_3679⟩ := card_i_union_le_of_finset_lem h hl
  have link : ∀ (l : Λ) (j : Fin n) E, AuxNs2909 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (aux_sym_6937 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (AuxNs4037.aux_lem_6633 j.2 hE)).symm
  have steps : aux_sym_8188 p (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) :=
      aux_sym_8188.aux_sym_39 fun l hl => (aux_lem_17675 (hI l hl)).smul _
  rw [S.sum_eq_of_nnreal_finset_lem_6 hI 𝒥 link hE a]
  exact (S.dist_sum_le_of_nnreal_lem_3 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left aux_sym_3679 (by positivity))

end Windows

open Classical in
theorem aux_lem_29214 : auxDef_10101 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := aux_lem_16577 (zmod_ne_zero_of_prime_lem_9 p) W
  obtain ⟨D⟩ := aux_lem_16472 (W := c.W')
  obtain ⟨S⟩ := aux_lem_6710 D hp
  have h : ∀ l ∈ Λ, aux_sym_1256.aux_sym_5591 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, AuxNs896 D η l := fun l => (aux_lem_16527 (h l l.2)).some
  choose T hT using fun l : Λ => aux_eq_lem_5299 (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := aux_eq_lem_6238 h hd T hp ⟨h0, h4⟩
  obtain ⟨h_step_48746, hK', e'⟩ := c.aux_lem_5180 𝒥 hK
  have hw : AuxNs4970.AuxNs5211 p η Λ := ⟨h, hd⟩
  refine ⟨h_step_48746, ⟨hK', fun aux_sym_8036 hI lam aux_sym_6910 => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.aux_sym_6360 Unit, c.g, c.F, aux_sym_8097 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.aux_decl_62 (e l j E hE))⟩⟩
  have ok := of_nnreal_lem_20 hw aux_sym_8036 hI aux_sym_6910
  obtain ⟨ξ, hξ⟩ := sc p W c D S (aux_sym_7302 η Λ) lam m aux_lem_23301 (aux_subset_lem_109 hI) ok
  obtain ⟨aux_sym_10288, aux_sym_4666⟩ := aux_eq_lem_6204 hw aux_sym_6910
  have zeta := S.aux_sym_9699 (n := m + 1) ok.pf ok.le
  rw [aux_sym_10288, aux_sym_4666] at zeta
  rw [aux_sym_10288] at hξ
  refine ⟨auxDef_12132 c (S.aux_sym_113 (aux_sym_9676 (aux_sym_7302 η Λ)) (m + 1)), ξ, of_nnreal_lem_42 c zeta, hξ, fun E a hE => ?_⟩
  have aux_sym_2084 : AuxNs1028.aux_sym_2084 h_step_48746 E a = c.aux_decl_62 (AuxNs1028.aux_sym_2084 𝒥 E a) := e' _ _
  rw [aux_sym_2084]
  exact (congrArg (· ^ 2) (c.aux_lem_6748.dist_eq _ _)).trans_le
    (dist_card_le_of_zmod_lem_4 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok aux_sym_6910 E a hE)

end aux_sym_5167.aux_sym_10058

end

end

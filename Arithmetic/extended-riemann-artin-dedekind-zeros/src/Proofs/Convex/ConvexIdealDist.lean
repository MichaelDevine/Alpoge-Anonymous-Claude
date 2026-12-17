module

public import Proofs.Measure.MeasureIdealFilterMem
public import Proofs.Convex.ConvexDistNnreal

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

def auxDef_1845 : Set B.T.toAuxStruct262.X := {m | B.aux_sym_195.aux_sym_10069 m = 0}

def auxDef_11215 : Set B.T.toAuxStruct262.X := {n | B.aux_sym_195.aux_sym_10069 n = 0 ∧ AuxNs311 B.T n.pt.1}

variable {B}

namespace ConvexIdealNs

theorem aux_eq_zero_lem_382 {n : B.T.toAuxStruct262.X} (h : AuxNs311 B.T n.pt.1) (hn : B.aux_sym_195.aux_sym_10069 n = 0)
    {m : B.T.toAuxStruct262.X} (hm : B.aux_sym_195.aux_sym_10069 m = 0) :
    (B.aux_sym_4025 n.pt.1 h).aux_sym_195.aux_sym_10069 ((aux_sym_79 h).symm m) = 0 := by
  have h1 := aux_sym_223.card_eq_lem_6 h ((aux_sym_79 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toAuxStruct262.aux_sym_10069 ((aux_sym_79 h).symm m).pt.1 = B.T.toAuxStruct262.aux_sym_10069 m.pt.1 :=
    congrArg B.T.toAuxStruct262.aux_sym_10069 (aux_eq_lem_16575 h m)
  have h3 : B.T.toAuxStruct262.aux_sym_10069 m.pt.1 = 0 := hm
  have h4 : B.T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 := hn
  show (B.T.aux_sym_4025 n.pt.1 h).toAuxStruct262.aux_sym_10069 ((aux_sym_79 h).symm m).pt.1 = 0
  linarith

theorem aux_eq_lem_9263 {n : B.T.toAuxStruct262.X} (h : AuxNs311 B.T n.pt.1) : aux_sym_79 h AuxNs423.o = n :=
  AuxNs423.ext (Subtype.ext (aux_eq_lem_1187 h))

theorem aux_eq_lem_4017 {z : M.F} (hz : auxDef_1821 z) : z.aux_sym_2728 = z := by
  unfold aux_sym_6440.aux_sym_2728
  rw [show z.aux_sym_181 = 0 from hz, neg_zero, aux_sym_6440.aux_eq_lem_6083]

theorem eq_of_dist_lem_14 {X : Type*} [MetricSpace X] [AuxNs355 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    AuxNs355.aux_sym_3431 x y t = p := by
  have hc := AuxNs355.dist_le_lem_306 x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (AuxNs355.aux_sym_3431 x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem dist_eq_lem_50 {n : B.T.toAuxStruct262.X} (h : AuxNs311 B.T n.pt.1) (x : (B.T.aux_sym_4025 n.pt.1 h).toAuxStruct262.X) :
    dist (aux_sym_79 h x) n = dist x AuxNs423.o := by
  have l := (aux_sym_79 h).dist_eq x AuxNs423.o
  rwa [aux_eq_lem_9263 h] at l

end ConvexIdealNs

theorem aux_lem_24775 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) : aux_sym_7026 B n 0 = n := by
  rw [aux_eq_lem_1595 hn.2, aux_sym_9762.aux_lem_1131]
  exact ConvexIdealNs.aux_eq_lem_9263 hn.2

theorem dist_le_lem_166 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {z z' : M.F} (hz : auxDef_1821 z)
    (hz' : auxDef_1821 z') : dist (aux_sym_7026 B n z) (aux_sym_7026 B n z') ≤ dist z z' := by
  rw [aux_eq_lem_1595 hn.2, aux_eq_lem_1595 hn.2]
  refine ((aux_sym_79 hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.dist_nnreal_eq_zero_lem z z').1
  rw [ConvexIdealNs.aux_eq_lem_4017 hz, ConvexIdealNs.aux_eq_lem_4017 hz'] at l
  exact l

theorem dist_eq_lem_76 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {z : M.F} (hz : auxDef_1821 z) :
    dist (aux_sym_7026 B n z) n = aux_sym_2804 z := by
  rw [aux_eq_lem_1595 hn.2]
  exact (ConvexIdealNs.dist_eq_lem_50 hn.2 _).trans
    (((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.dist_eq_lem_21 z).trans (by rw [ConvexIdealNs.aux_eq_lem_4017 hz]))

theorem aux_le_lem_8508 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {y z : M.F} (hy : auxDef_1821 y)
    (hz : auxDef_1821 z) : B.aux_sym_195.b y n + aux_sym_6129 y z ≤ B.aux_sym_195.b y (aux_sym_7026 B n z) := by
  have hm : B.aux_sym_195.aux_sym_10069 (aux_sym_7026 B n z) = 0 := (aux_eq_lem_2056 hn.2 z).trans hn.1
  have e1 := aux_eq_lem_2845 hn.2 hn.1 y hm
  have aux_sym_7858 : (aux_sym_79 hn.2).symm (aux_sym_7026 B n z) = (B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.aux_sym_344 z := by
    rw [aux_eq_lem_1595 hn.2]
    exact (aux_sym_79 hn.2).symm_apply_apply _
  rw [aux_sym_7858] at e1
  have e2 := ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.dist_eq_zero_lem_4 y z).1
  rw [ConvexIdealNs.aux_eq_lem_4017 hy, ConvexIdealNs.aux_eq_lem_4017 hz] at e2
  linarith

theorem dist_le_lem_350 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {m : B.T.toAuxStruct262.X}
    (hm : m ∈ auxDef_1845 B) {y : M.F} (hy : auxDef_1821 y) :
    dist m (aux_sym_7026 B n y) ^ 2 ≤ dist m n ^ 2 + aux_sym_2804 y ^ 2 - 2 * (B.aux_sym_195.b y m - B.aux_sym_195.b y n) := by
  have hm0 : B.aux_sym_195.aux_sym_10069 m = 0 := hm
  have hm' := ConvexIdealNs.aux_eq_zero_lem_382 hn.2 hn.1 hm0
  have e1 := aux_eq_lem_2845 hn.2 hn.1 y hm0
  have e2 := ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.dist_eq_zero_lem_4 y y).2 _ hm'
  rw [ConvexIdealNs.aux_eq_lem_4017 hy, e1] at e2
  have d1 : dist m (aux_sym_7026 B n y) = dist ((aux_sym_79 hn.2).symm m) ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.aux_sym_344 y) := by
    rw [aux_eq_lem_1595 hn.2]
    calc dist m (aux_sym_79 hn.2 ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.aux_sym_344 y))
        = dist (aux_sym_79 hn.2 ((aux_sym_79 hn.2).symm m)) (aux_sym_79 hn.2 ((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.aux_sym_344 y)) := by
          rw [(aux_sym_79 hn.2).apply_symm_apply]
      _ = _ := (aux_sym_79 hn.2).dist_eq _ _
  have d2 : dist m n = dist ((aux_sym_79 hn.2).symm m) AuxNs423.o := by
    have l := ConvexIdealNs.dist_eq_lem_50 hn.2 ((aux_sym_79 hn.2).symm m)
    rwa [(aux_sym_79 hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem dist_le_lem_305 {m m' : B.T.toAuxStruct262.X} (hm : m ∈ auxDef_1845 B) (hm' : m' ∈ auxDef_1845 B)
    {y y' : M.F} (hy : auxDef_1821 y) (hy' : auxDef_1821 y') :
    |(B.aux_sym_195.b y m - B.aux_sym_195.b y' m) - (B.aux_sym_195.b y m' - B.aux_sym_195.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.aux_sym_195.dist_nnreal_eq_zero_lem y y').2.2.2.2 m m' hm hm'
  rwa [ConvexIdealNs.aux_eq_lem_4017 hy, ConvexIdealNs.aux_eq_lem_4017 hy'] at l

theorem aux_eq_zero_lem_133 {m : B.T.toAuxStruct262.X} (hm : m ∈ auxDef_1845 B) : B.aux_sym_195.b 0 m = 0 := by
  have l := B.aux_sym_195.aux_sym_1544 0 0 0 m
  rw [aux_sym_6440.aux_eq_lem_6083, aux_sym_10020.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem eq_of_nnreal_lem_35 {m : B.T.toAuxStruct262.X} (hm : m ∈ auxDef_1845 B) (ξ : ℝ≥0) {y : M.F}
    (hy : auxDef_1821 y) : B.aux_sym_195.b (ξ • y) m = ξ * B.aux_sym_195.b y m := by
  have l := B.aux_sym_195.aux_sym_1544 ξ 0 y m
  rwa [aux_sym_6440.aux_eq_lem_6083] at l

theorem convex_lem_14 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {y z : M.F} (hy : auxDef_1821 y)
    (hz : auxDef_1821 z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.aux_sym_195.b y (aux_sym_7026 B n (s.toNNReal • z)) := by
  have h_step_45986 : AuxNs355.AuxNs2942 (fun ξ : ℝ≥0 => aux_sym_7026 B n (ξ • z)) (aux_sym_2804 z.aux_sym_2728) := by
    intro s t
    show dist (aux_sym_7026 B n (s • z)) (aux_sym_7026 B n (t • z)) = _
    rw [aux_eq_lem_1595 hn.2, aux_eq_lem_1595 hn.2]
    exact ((aux_sym_79 hn.2).dist_eq _ _).trans (((B.aux_sym_4025 n.pt.1 hn.2).aux_sym_195.dist_nnreal_eq_zero_lem z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have h_step_52723 : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have aux_sym_2202 : aux_sym_7026 B n (((1 - b) • s + b • s').toNNReal • z) =
      AuxNs355.aux_sym_3431 (aux_sym_7026 B n (s.toNNReal • z)) (aux_sym_7026 B n (s'.toNNReal • z)) b := by
    symm
    apply ConvexIdealNs.eq_of_dist_lem_14 hb1
    · have r1 := h_step_45986 (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := h_step_45986 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_step_52723,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := h_step_45986 (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := h_step_45986 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_step_52723,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.aux_sym_195.b y (aux_sym_7026 B n (s.toNNReal • z)) + b • B.aux_sym_195.b y (aux_sym_7026 B n (s'.toNNReal • z)) ≤
    B.aux_sym_195.b y (aux_sym_7026 B n (((1 - b) • s + b • s').toNNReal • z))
  rw [aux_sym_2202, smul_eq_mul, smul_eq_mul]
  exact B.aux_sym_195.aux_sym_1938 y _ _ b hb1

variable (B)

def AuxNs281.auxDef_6411 : AuxNs6320 (M.Sub Unit) B.T.toAuxStruct262.X where
  Z := auxDef_1845 B
  AuxStruct50 := auxDef_11215 B
  R := aux_sym_7026 B
  b := B.aux_sym_195.b
  fld_853 := fun _ hn => hn.1
  fld_336 := fun n hn z _ => by
    show B.aux_sym_195.aux_sym_10069 (aux_sym_7026 B n z) = 0
    rw [aux_eq_lem_2056 hn.2]
    exact hn.1
  fld_2907 := fun n hn z _ a ha => ⟨by
    show B.aux_sym_195.aux_sym_10069 (aux_sym_7026 B n z) = 0
    rw [aux_eq_lem_2056 hn.2]
    exact hn.1, aux_lem_4752 hn.2 ha⟩
  aux_sym_8734 := fun _ hn => aux_lem_24775 hn
  dist_fld_7 := fun _ hn _ _ hz hz' => dist_le_lem_166 hn hz hz'
  dist_fld_10 := fun _ hn _ hn' z _ => dist_le_lem_213 hn.2 hn'.2 hn.1 hn'.1 z
  dist_fld_6 := fun _ hn _ hz => dist_eq_lem_76 hn hz
  fld_824 := fun _ hn _ _ hy hz => aux_le_lem_8508 hn hy hz
  cmp := fun _ hn _ hm _ hy => dist_le_lem_350 hn hm hy
  aux_sym_2541 := fun _ hm _ hm' _ _ hy hy' => dist_le_lem_305 hm hm' hy hy'
  aux_sym_4556 := fun _ hm => aux_eq_zero_lem_133 hm
  aux_sym_1544 := fun _ hm ξ _ hy => eq_of_nnreal_lem_35 hm ξ hy
  aux_sym_766 := fun _ hn _ _ hy hz => convex_lem_14 hn hy hz

end aux_sym_10207.AuxNs1824

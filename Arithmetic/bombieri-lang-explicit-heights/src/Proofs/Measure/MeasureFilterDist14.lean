module

public import Proofs.Measure.MeasureIntegralFilter
public import Proofs.Topology.FilterDistFinsetDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs549
variable {A : aux_sym_279} (d : AuxNs273 A) (ν : A.AuxNs3) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : aux_sym_4202 aux_sym_247) : A.AuxNs3 :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.aux_eq_lem_12039 ℓ g _).1.trans (ν.aux_sym_10069 ℓ)⟩
def aux_decl_365 (s : Finset (Fin B)) : A.AuxNs3 := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.aux_sym_10069⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ

theorem log_le_lem_856 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem aux_sym_1094 (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_le_lem_856 ℓ)

theorem aux_eq_lem_6145 (g : aux_sym_4202 aux_sym_247) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.aux_eq_lem_12039 ℓ g (ν.n ℓ)).2]; rfl

theorem aux_eq_lem_5131 : aux_decl_365 ν c .univ = ν := by simp [aux_decl_365]

theorem aux_eq_lem_11089 (g : aux_sym_4202 aux_sym_247) (hy : A.AuxNs1526 y) : d.aux_sym_7532 (move ν g) (A.toAuxStruct53.aux_sym_192 g y) = d.aux_sym_7532 ν y := by
  rw [AuxNs273.aux_sym_7532, AuxNs273.aux_sym_7532, d.aux_eq_lem_5493 g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.aux_eq_lem_8588 ℓ g y y _).2)

theorem aux_eq_lem_12305 {g : aux_sym_4202 aux_sym_247} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.AuxNs1526 y) :
    d.aux_sym_7532 ν (A.toAuxStruct53.aux_sym_192 g y) = d.aux_sym_7532 ν y := by
  rw [← aux_eq_lem_11089 d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem aux_lem_4672 (g : aux_sym_4202 aux_sym_247) {δ R : ℝ} (h : AuxNs3783 y δ R) : AuxNs3783 (A.toAuxStruct53.aux_sym_192 g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem aux_sym_5875 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757]; rfl

theorem aux_eq_lem_4066 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  rw [aux_sym_5875, aux_sym_2804, aux_sym_2804, ← (A.toAuxStruct53.aux_lem_11934 g).dist_eq y.aux_sym_2728 0, A.toAuxStruct53.aux_sym_4690]

theorem dist_le_lem_21 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.aux_sym_2728 z.aux_sym_2728 * dist (ν.n ℓ) AuxNs423.o := by
  have := ((A.pl ℓ).dist_nnreal_eq_zero_lem y z).2.2.2.2 _ _ (ν.aux_sym_10069 ℓ) (A.pl ℓ).aux_eq_zero_lem_1065
  rw [(A.pl ℓ).aux_eq_zero_lem_492, (A.pl ℓ).aux_eq_zero_lem_492, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem le_of_finset_lem_72 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.AuxNs1526 y) :
    -d.aux_sym_7532 (aux_decl_365 ν c s) y ≤ B * a * aux_sym_2804 y.aux_sym_2728 := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have aux_sym_10853 : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ) * aux_sym_2804 y.aux_sym_2728 := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_le_lem_856 ℓ)) (aux_sym_6881 _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).dist_le_lem_175 y (ν.n ℓ))) (log_le_lem_856 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (aux_sym_6881 y.aux_sym_2728)
  rw [AuxNs273.aux_sym_7532]
  simp only [aux_decl_365]
  linarith [d.aux_sym_3481 hy]

theorem log_finset_eq_lem_2 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    aux_sym_18 d (aux_decl_365 ν c .univ) Λ y - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [aux_sym_18, AuxNs273.aux_sym_7532, aux_decl_365, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem aux_le_lem_7074 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (aux_sym_18 d (aux_decl_365 ν c .univ) Λ y - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ y) -
      (aux_sym_18 d (aux_decl_365 ν c .univ) Λ z - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.aux_sym_2728 z.aux_sym_2728 := by
  rw [log_finset_eq_lem_2, log_finset_eq_lem_2, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (dist_le_lem_21 ν ℓ y z) (log_le_lem_856 ℓ)
  linarith

theorem le_of_finset_lem_38 {I J : Finset aux_sym_247} (h : I ⊆ J) : aux_sym_472 (aux_sym_3124 J) ≤ aux_sym_472 (aux_sym_3124 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem eq_of_finset_i_union_lem {I : Fin B → Finset aux_sym_247} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : aux_sym_4202 aux_sym_247} (hg : g ∈ aux_sym_472 (aux_sym_3124 (s.biUnion I))) (hy : A.AuxNs1526 y) :
    aux_sym_18 d (aux_decl_365 ν c s) Λ (A.toAuxStruct53.aux_sym_192 g y) = aux_sym_18 d (aux_decl_365 ν c s) Λ y := by
  rw [aux_sym_18, aux_sym_18, aux_eq_lem_4066, aux_eq_lem_12305 d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (le_of_finset_lem_38 (Finset.subset_biUnion_of_mem I hs) hg)

theorem aux_sym_385 [NeZero B] {I : Fin B → Finset aux_sym_247} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ aux_sym_6503 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.aux_sym_7532 ν z ≤ Λ / 2 * aux_sym_2804 z.aux_sym_2728 ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (aux_sym_1094 ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ aux_sym_6503 A δ (r * δ), aux_sym_18 d (aux_decl_365 ν c s) Λ y ≤ B * a * aux_sym_2804 y.aux_sym_2728 := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (le_of_finset_lem_72 d ν c ha s hy.1)
  have aux_sym_1205 : ∀ s, AuxNs2831 (aux_sym_6503 A δ (r * δ)) aux_sym_6440.aux_sym_2728 Λ ε (aux_sym_18 d (aux_decl_365 ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (aux_le_lem_3027 (aux_sym_1852 A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := dist_log_le_lem_45 d (aux_decl_365 ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, aux_sym_3679⟩ := dist_card_le_of_finset_lem (X := A.M.F) ⟨0, A.toAuxStruct53.aux_sym_4690⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.aux_sym_192 g, aux_lem_4672 g hy.2⟩) aux_sym_5875 hΛ hε a0 aux_sym_1205
    (fun s g hg y hy => eq_of_finset_i_union_lem d ν c fixed Λ s hg hy.1) fun i y _ z _ => aux_le_lem_7074 d ν c ha Λ i y z
  have small : aux_sym_2804 y.aux_sym_2728 ≤ dist y.aux_sym_2728 q := by
    have := aux_sym_6440.dist_le_lem_184 (aux_sym_1852 A) y.aux_sym_2728 q
    rwa [aux_sym_6440.aux_eq_lem_9342 (aux_sym_1852 A), A.aux_eq_zero_lem_467 q hq] at this
  refine ⟨aux_sym_2804 y.aux_sym_2728, (pow_le_pow_left₀ (aux_sym_6881 _) small 2).trans (by simpa using aux_sym_3679), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [aux_eq_lem_5131, aux_sym_18] at this
  linarith

end AuxNs549
end aux_sym_4249

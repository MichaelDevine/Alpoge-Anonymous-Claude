module
public import Proofs.Measure.MeasureIntegralFilter8
public import Proofs.Topology.FilterDistFinsetDefs2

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

theorem aux_eq_lem_6145 (g : aux_sym_4202 aux_sym_247) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) AuxNs423.o * _ = _
  conv_lhs => rw [← (A.aux_eq_lem_12039 ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem aux_eq_lem_5131 : aux_decl_365 ν c .univ = ν := by
  cases ν
  simp [aux_decl_365]

theorem aux_eq_lem_11089 (g : aux_sym_4202 aux_sym_247) (hy : A.AuxNs1526 y) : d.aux_sym_7532 (move ν g) (A.toAuxStruct53.aux_sym_192 g y) = d.aux_sym_7532 ν y := by
  simp only [AuxNs273.aux_sym_7532, move, d.aux_eq_lem_5493 g hy, (A.aux_eq_lem_8588 _ g y y _).2]

theorem aux_eq_lem_12305 {g : aux_sym_4202 aux_sym_247} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.AuxNs1526 y) :
    d.aux_sym_7532 ν (A.toAuxStruct53.aux_sym_192 g y) = d.aux_sym_7532 ν y := by
  simp only [AuxNs273.aux_sym_7532, d.aux_eq_lem_5493 g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.aux_eq_lem_8588 ℓ g y y _).2]

theorem aux_lem_4672 (g : aux_sym_4202 aux_sym_247) {δ R : ℝ} (h : AuxNs3783 y δ R) : AuxNs3783 (A.toAuxStruct53.aux_sym_192 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toAuxStruct53.aux_sym_4406, A.toAuxStruct53.aux_sym_4406, h1 a]
  · rw [A.toAuxStruct53.aux_sym_4406, h2]
    exact AuxStruct26.Hom.aux_eq_lem_15408 _
  · rw [A.toAuxStruct53.aux_sym_4406, h3 a ha]
    exact AuxStruct26.Hom.aux_sym_7875 _

theorem aux_sym_5875 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 := by
  show (A.toAuxStruct53.aux_sym_192 g y).aux_sym_366 (-(A.toAuxStruct53.aux_sym_192 g y).aux_sym_181) = _
  rw [A.toAuxStruct53.aux_eq_lem_14757, ← A.toAuxStruct53.aux_eq_lem_2644]
  rfl

theorem aux_eq_lem_4066 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  rw [aux_sym_5875]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toAuxStruct53.aux_sym_4690 g]
  exact (A.toAuxStruct53.aux_lem_11934 g).dist_eq _ _

theorem dist_le_lem_21 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.aux_sym_2728 z.aux_sym_2728 * dist (ν.n ℓ) AuxNs423.o := by
  have h := ((A.pl ℓ).dist_nnreal_eq_zero_lem y z).2.2.2.2 (ν.n ℓ) AuxNs423.o (ν.aux_sym_10069 ℓ) (A.pl ℓ).aux_eq_zero_lem_1065
  rw [(A.pl ℓ).aux_eq_zero_lem_492, (A.pl ℓ).aux_eq_zero_lem_492, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem le_of_finset_lem_72 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.AuxNs1526 y) :
    -d.aux_sym_7532 (aux_decl_365 ν c s) y ≤ B * a * aux_sym_2804 y.aux_sym_2728 := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have aux_sym_805 : ∀ ℓ ∈ (aux_decl_365 ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      aux_sym_2804 y.aux_sym_2728 * (dist (ν.n ℓ) AuxNs423.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).dist_le_lem_175 y (ν.n ℓ)), log_le_lem_856 ℓ]
  have sub : ∑ ℓ ∈ (aux_decl_365 ν c s).supp, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (log_le_lem_856 ℓ)).trans tot
  have := Finset.sum_le_sum aux_sym_805
  rw [← Finset.mul_sum] at this
  simp only [AuxNs273.aux_sym_7532, aux_decl_365] at *
  nlinarith [d.aux_sym_3481 hy, aux_sym_6881 y.aux_sym_2728]

theorem log_finset_eq_lem_2 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    aux_sym_18 d (aux_decl_365 ν c .univ) Λ y - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [aux_sym_18, AuxNs273.aux_sym_7532, aux_decl_365, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem aux_le_lem_7074 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (aux_sym_18 d (aux_decl_365 ν c .univ) Λ y - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ y) -
      (aux_sym_18 d (aux_decl_365 ν c .univ) Λ z - aux_sym_18 d (aux_decl_365 ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.aux_sym_2728 z.aux_sym_2728 := by
  rw [log_finset_eq_lem_2, log_finset_eq_lem_2, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.aux_sym_2728 z.aux_sym_2728 * (dist (ν.n ℓ) AuxNs423.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (dist_le_lem_21 ν ℓ y z) (log_le_lem_856 ℓ)
          linarith
    _ = size ν c i * dist y.aux_sym_2728 z.aux_sym_2728 := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.aux_sym_2728 z.aux_sym_2728 := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem le_of_finset_lem_38 {I J : Finset aux_sym_247} (h : I ⊆ J) : aux_sym_472 (aux_sym_3124 J) ≤ aux_sym_472 (aux_sym_3124 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem eq_of_finset_i_union_lem {I : Fin B → Finset aux_sym_247} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : aux_sym_4202 aux_sym_247} (hg : g ∈ aux_sym_472 (aux_sym_3124 (s.biUnion I))) (hy : A.AuxNs1526 y) :
    aux_sym_18 d (aux_decl_365 ν c s) Λ (A.toAuxStruct53.aux_sym_192 g y) = aux_sym_18 d (aux_decl_365 ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (aux_decl_365 ν c s).supp, g • (aux_decl_365 ν c s).n ℓ = (aux_decl_365 ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (le_of_finset_lem_38 (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [aux_sym_18, aux_eq_lem_12305 d _ fix hy, aux_eq_lem_4066]

theorem aux_sym_385 [NeZero B] {I : Fin B → Finset aux_sym_247} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ aux_sym_6503 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.aux_sym_7532 ν z ≤ Λ / 2 * aux_sym_2804 z.aux_sym_2728 ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (aux_sym_1094 ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ aux_sym_6503 A δ (r * δ), aux_sym_18 d (aux_decl_365 ν c s) Λ y ≤ B * a * aux_sym_2804 y.aux_sym_2728 := fun s y
      hy => by
    have := le_of_finset_lem_72 d ν c ha s hy.1
    simp only [aux_sym_18]
    nlinarith [aux_sym_6881 y.aux_sym_2728]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := dist_card_le_of_finset_lem (X := A.M.F)
    ⟨0, fun g => (A.toAuxStruct53.aux_eq_lem_22 g 0).trans (A.toAuxStruct53.aux_sym_4690 g)⟩ hI ⟨z, hz⟩
    (π := aux_sym_6440.aux_sym_2728) (fun g y hy => by
      rw [A.toAuxStruct53.aux_eq_lem_22]
      exact ⟨hy.1.aux_sym_192 g, aux_lem_4672 g hy.2⟩)
    (fun g y => by rw [A.toAuxStruct53.aux_eq_lem_22, A.toAuxStruct53.aux_eq_lem_22, aux_sym_5875]) hΛ hε ha0
    (Ψ := fun s => aux_sym_18 d (aux_decl_365 ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (aux_le_lem_3027 (aux_sym_1852 A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := dist_log_le_lem_45 d (aux_decl_365 ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toAuxStruct53.aux_eq_lem_22]; exact eq_of_finset_i_union_lem d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => aux_le_lem_7074 d ν c ha Λ i y w)
  have q0 : q.aux_sym_2728 = 0 := A.aux_eq_zero_lem_467 q fun g => (A.toAuxStruct53.aux_eq_lem_22 g q).symm.trans (hq g)
  have h_step_37182 : aux_sym_2804 y.aux_sym_2728 ≤ dist y.aux_sym_2728 q := by
    have := aux_sym_6440.dist_le_lem_184 (aux_sym_1852 A) y.aux_sym_2728 q
    rwa [aux_sym_6440.aux_eq_lem_9342 (aux_sym_1852 A), q0] at this
  refine ⟨aux_sym_2804 y.aux_sym_2728, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (aux_sym_6881 _) h_step_37182 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [aux_sym_18, aux_eq_lem_5131] at h1 h2
    nlinarith [aux_sym_6881 y.aux_sym_2728]

end AuxNs549
end aux_sym_4249

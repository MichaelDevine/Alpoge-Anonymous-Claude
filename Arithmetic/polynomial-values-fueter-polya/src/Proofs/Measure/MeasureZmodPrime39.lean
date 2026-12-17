module

public import Proofs.ZMod.AlgHomZmodPrimeEq
public import Proofs.Measure.MeasureIntegralEnnreal
public import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_10033 AuxStruct26 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def nnrealDef_230 (L : OnePoint K → aux_sym_6424 M) (c : ℝ≥0) (s : OnePoint K) : aux_sym_6424 (aux_sym_3472 M) :=
  aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L s) ⊞₂ c • aux_sym_3447 M s

section One
variable (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem of_nnreal_lem_73 (h : s ≠ s') (c : ℝ≥0) (x : aux_sym_6424 M) :
    aux_sym_5591 (c • aux_sym_3447 M s) (c • aux_sym_3447 M s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 x) :=
  aux_sym_5591.aux_lem_238 (((aux_lem_6935 hM h).aux_sym_6701 _).1 (aux_lem_12994 hM s s' x)) c

theorem aux_lem_2349 (h : s ≠ s') (o : aux_sym_6440.aux_sym_9799 (L s) (L s')) : aux_sym_6440.aux_sym_9799 (nnrealDef_230 L c s) (nnrealDef_230 L c s') :=
  (aux_lem_24100 (aux_lem_20007 (aux_lem_6935 hM h) c) ((aux_iff_lem_1520 _ _).2 o) (of_nnreal_lem_73 hM h c _) (of_nnreal_lem_73 hM h c _)).1

theorem aux_lem_24457 (h : s ≠ s') (o : aux_sym_6440.aux_sym_9799 (L s) (L s')) {y : aux_sym_6424 M} (k : aux_sym_6440.AuxNs5301 (L s) (L s') y) :
    aux_sym_6440.AuxNs5301 (nnrealDef_230 L c s) (nnrealDef_230 L c s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 y) :=
  ((aux_lem_2349 hM h o).aux_sym_6701 _).2 <|
    (aux_lem_24100 (aux_lem_20007 (aux_lem_6935 hM h) c) ((aux_iff_lem_1520 _ _).2 o) (of_nnreal_lem_73 hM h c _) (of_nnreal_lem_73 hM h c _)).2 _
      (of_nnreal_lem_73 hM h c y) ((((aux_iff_lem_1520 _ _).2 o).aux_sym_6701 _).1 (aux_lem_13510 _ _ o k))

theorem aux_eq_lem_469 (hc : c ≠ 0) (s : OnePoint K) : (nnrealDef_230 L c s).aux_decl_3 = (L s).aux_decl_3 ∗ aux_sym_5831 (c * (1 / 2)) := by
  have prod := aux_sym_6440.prod_eq_lem_18 (x := aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L s)) (y := c • aux_sym_3447 M s) fun a b =>
    aux_eq_lem_9936 (aux_eq_lem_2795 hM) ⟨_, rfl⟩ ⟨s, _, aux_sym_6440.aux_sym_10291 hc _ b⟩
  rw [nnrealDef_230, aux_sym_6440.aux_eq_lem_12986, prod, aux_decl_926, aux_sym_6440.aux_eq_lem_5424,
    eq_of_nnreal_lem_408 (x := aux_sym_3447 M s) (aux_lem_4677 (L := AuxNs420 (aux_sym_3472 M)) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s)) hc]
  rfl

theorem dist_eq_lem_136 (s : OnePoint K) : dist (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L s)) (nnrealDef_230 L c s) = c * (1 / 2) := by
  rw [nnrealDef_230, dist_eq_lem_127, aux_eq_lem_14871, aux_sym_3447, aux_eq_lem_15156 (L := AuxNs420 (aux_sym_3472 M)) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_iff_lem_15 {L : OnePoint K → aux_sym_6424 M} {y : aux_sym_6424 M} : auxDef_1809 L y ↔
    aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (0 : ZMod p))) (L (aux_sym_138 p (1 : ZMod p))) y ∧
      aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (0 : ZMod p))) (L (aux_sym_138 p .infty)) y ∧
        aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (1 : ZMod p))) (L (aux_sym_138 p .infty)) y := by
  rw [aux_sym_3539, aux_sym_8146, aux_sym_2753, auxDef_1809]

omit [CharP K p] [IsAlgClosed K] in
theorem aux_lem_14927 {M' : aux_sym_3844.{0} K} {L : OnePoint K → aux_sym_6424 M} {L' : OnePoint K → aux_sym_6424 M'} {y : aux_sym_6424 M} {y' : aux_sym_6424 M'}
    (h : ∀ s s', s ≠ s' → aux_sym_6440.AuxNs5301 (L (aux_sym_138 p s)) (L (aux_sym_138 p s')) y → aux_sym_6440.AuxNs5301 (L' (aux_sym_138 p s)) (L' (aux_sym_138 p s')) y')
    (k : auxDef_1809 L y) : auxDef_1809 L' y' :=
  (zmod_iff_lem_15 p).2 (((zmod_iff_lem_15 p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem nnreal_lem_34 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (i : ℕ) :
    AuxNs1729 p (nnrealDef_230 L ((p : ℝ≥0) ^ i)⁻¹) where
  aux_sym_2786 s s' h := aux_lem_2349 hM ((aux_sym_138 p).injective.ne h) (hL.aux_sym_2786 s s' h)
  aux_sym_4357 s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (aux_eq_lem_2309 p (aux_decl_114 K) (fun v => aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 M v)
      (aux_sym_138 p s) (aux_eq_lem_2795 hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, aux_sym_6440.aux_sym_10291 ne _ a⟩).trans ?_
    rw [aux_eq_lem_12801, hL.aux_sym_4357 s, (nnreal_lem_3 p (aux_lem_24902 p hM) i).aux_sym_4357 s, nnrealDef_230]

omit [IsAlgClosed K] in
theorem aux_eq_lem_8382 {N P : aux_sym_3844.{0} K} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : ∀ A, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
    {ψ : N.toAuxStruct26.Hom P.toAuxStruct26} (hψ : ∀ A, aux_sym_6360 (M := P) (ψ.app Unit A) = aux_sym_6360 A) (A : M.Sub Unit) :
    aux_sym_6360 (M := P) ((ψ.comp φ).app Unit A) = aux_sym_6360 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem aux_eq_lem_6252 {N P : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (hφ) (ψ : N.toAuxStruct26.Hom P.toAuxStruct26) (hψ) (x : aux_sym_6424 M) :
    aux_decl_926 (ψ.comp φ) (aux_eq_lem_8382 hφ hψ) x = aux_decl_926 ψ hψ (aux_decl_926 φ hφ x) := aux_sym_6440.ext rfl

structure AuxNs3481 (L : OnePoint K → aux_sym_6424 M) (r : ℝ) (ν : Measure ℝ) where
  N : aux_sym_3844.{0} K
  mass : N.aux_sym_127 = 1
  φ : M.toAuxStruct26.Hom N.toAuxStruct26
  aux_sym_5413 : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A
  T : OnePoint K → aux_sym_6424 N
  aux_sym_10049 : AuxNs1729 p T
  aux_sym_10934 : ∀ s s' y, s ≠ s' → aux_sym_6440.AuxNs5301 (L (aux_sym_138 p s)) (L (aux_sym_138 p s')) y →
    aux_sym_6440.AuxNs5301 (T (aux_sym_138 p s)) (T (aux_sym_138 p s')) (aux_decl_926 φ aux_sym_5413 y)
  dist_le : ∀ s, dist (T s) (aux_decl_926 φ aux_sym_5413 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, aux_sym_6440.AuxNs381 y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).aux_decl_133 A)
  law : ∀ s, (T s).aux_decl_3 = (L s).aux_decl_3 ∗ ν

variable {p} {L : OnePoint K → aux_sym_6424 M} {r r' : ℝ} {ν : Measure ℝ}

def AuxNs3481.aux_sym_256 (hM : M.aux_sym_127 = 1) (hL : AuxNs1729 p L) : AuxNs3481 p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.aux_decl_6 _
  aux_sym_5413 _ := rfl
  T := L
  aux_sym_10049 := hL
  aux_sym_10934 _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ aux_sym_6440.of_nnreal_lem_371 (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def AuxNs3481.aux_decl_289 [SFinite ν] (S : AuxNs3481 p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    AuxNs3481 p L r' (ν ∗ aux_sym_5831 ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := aux_sym_3472 S.N
  mass := aux_eq_lem_10617 S.mass
  φ := (auxDef_14113 S.N).comp S.φ
  aux_sym_5413 := aux_eq_lem_8382 S.aux_sym_5413 aux_eq_lem_1251
  T := nnrealDef_230 S.T ((p : ℝ≥0) ^ i)⁻¹
  aux_sym_10049 := nnreal_lem_34 p S.mass S.aux_sym_10049 i
  aux_sym_10934 s s' y ne k := by
    rw [aux_eq_lem_6252 S.φ S.aux_sym_5413 _ aux_eq_lem_1251]
    exact aux_lem_24457 S.mass ((aux_sym_138 p).injective.ne ne) (S.aux_sym_10049.aux_sym_2786 s s' ne) (S.aux_sym_10934 s s' y ne k)
  dist_le s := by
    rw [aux_eq_lem_6252 S.φ S.aux_sym_5413 _ aux_eq_lem_1251]
    refine (dist_triangle_left _ _ (aux_decl_926 (auxDef_14113 S.N) aux_eq_lem_1251 (S.T s))).trans ?_
    have := (aux_lem_16599 (auxDef_14113 S.N) aux_eq_lem_1251).dist_eq (S.T s) (aux_decl_926 S.φ S.aux_sym_5413 (L s))
    exact (add_le_add (dist_eq_lem_136 S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, aux_sym_3679⟩ := S.tail s A
    refine ⟨aux_decl_926 (auxDef_14113 S.N) aux_eq_lem_1251 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 S.N s,
      (AuxNs381.box (AuxNs381.aux_decl_211 _ _ _ hy) ((aux_lem_6903 _).smul _)).mono (by linarith), (dist_lem_19 ..).trans ?_⟩
    rwa [dist_self, add_zero, (aux_lem_16599 _ _).dist_eq]
  law s := by
    rw [aux_eq_lem_469 S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def aux_sym_7837 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem aux_lt_lem_452 (i₀ n : ℕ) : 0 < aux_sym_7837 p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold aux_sym_7837
  positivity

theorem aux_le_lem_3371 (i₀ n : ℕ) : 2 * aux_sym_7837 p i₀ (n + 1) ≤ aux_sym_7837 p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : aux_sym_7837 p i₀ n = p * aux_sym_7837 p i₀ (n + 1) := by
    simp only [aux_sym_7837, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (aux_lt_lem_452 _ _).le

theorem aux_nonempty_lem_107 (hM : M.aux_sym_127 = 1) (hL : AuxNs1729 p L) (i₀ n : ℕ) :
    Nonempty (AuxNs3481 p L (aux_sym_7837 p i₀ 0 - aux_sym_7837 p i₀ n) (measureDef_11 (aux_sym_7837 p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨AuxNs3481.aux_sym_256 hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.aux_decl_289 (i₀ + n) ?_⟩
    change _ + aux_sym_7837 p i₀ n * _ ≤ _
    linarith [aux_le_lem_3371 (p := p) i₀ n]
end aux_sym_4249.aux_sym_1256.AuxNs5076

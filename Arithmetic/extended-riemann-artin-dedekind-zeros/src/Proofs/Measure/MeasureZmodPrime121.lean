module
public import Proofs.ZMod.AlgHomZmodPrimeEq2
public import Proofs.Measure.MeasureIntegralEnnreal2
public import Proofs.Measure.MeasureFilterEnnrealEq10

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

omit [IsAlgClosed K] in
private theorem aux_ne_lem_255 (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem of_nnreal_lem_73 (h : s ≠ s') (c : ℝ≥0) (x : aux_sym_6424 M) :
    aux_sym_5591 (c • aux_sym_3447 M s) (c • aux_sym_3447 M s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 x) :=
  ((aux_lem_6935 hM h).aux_iff_lem_232.1 (aux_lem_12994 hM s s' x)).aux_lem_238 c

theorem aux_lem_2349 (h : s ≠ s') (o : aux_sym_6440.aux_sym_9799 (L s) (L s')) : aux_sym_6440.aux_sym_9799 (nnrealDef_230 L c s) (nnrealDef_230 L c s') :=
  (aux_lem_24100 ((aux_lem_6935 hM h).smul c) (aux_lem_8935 _ _ o) (of_nnreal_lem_73 hM h c _) (of_nnreal_lem_73 hM h c _)).1

theorem aux_lem_24457 (h : s ≠ s') (o : aux_sym_6440.aux_sym_9799 (L s) (L s')) {y : aux_sym_6424 M} (k : aux_sym_6440.AuxNs5301 (L s) (L s') y) :
    aux_sym_6440.AuxNs5301 (nnrealDef_230 L c s) (nnrealDef_230 L c s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 y) := by
  refine (aux_lem_2349 hM h o).aux_iff_lem_232.2 ((aux_lem_24100 ((aux_lem_6935 hM h).smul c) (aux_lem_8935 _ _ o)
    (of_nnreal_lem_73 hM h c _) (of_nnreal_lem_73 hM h c _)).2 _ (of_nnreal_lem_73 hM h c _) ?_)
  have e := o.aux_iff_lem_232.1 k
  rwa [aux_sym_5591, aux_eq_lem_15852, aux_eq_lem_15852]

theorem aux_eq_lem_469 (hc : c ≠ 0) (s : OnePoint K) : (nnrealDef_230 L c s).aux_decl_3 = (L s).aux_decl_3 ∗ aux_sym_5831 (c * (1 / 2)) := by
  have e : (aux_sym_3447 M s).aux_decl_3 = aux_sym_5831 (1 / 2) := aux_lem_4677 (L := (aux_sym_3472 M).Sub Unit) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s)
  rw [nnrealDef_230, aux_sym_6440.aux_eq_lem_12986, aux_sym_6440.prod_eq_lem_18, aux_eq_lem_3425, eq_of_nnreal_lem_408 e hc]
  · rfl
  · intro a b
    exact aux_eq_lem_9936 (aux_eq_lem_2795 hM) ⟨_, rfl⟩ ⟨s, b / c, aux_sym_6440.aux_sym_10291 hc _ _⟩

theorem dist_eq_lem_136 (s : OnePoint K) : dist (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L s)) (nnrealDef_230 L c s) = c * (1 / 2) := by
  rw [nnrealDef_230, dist_eq_lem_127, aux_eq_lem_14871, aux_sym_3447, aux_eq_lem_15156 (L := (aux_sym_3472 M).Sub Unit) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_iff_lem_15 {L : OnePoint K → aux_sym_6424 M} {y : aux_sym_6424 M} : auxDef_1809 L y ↔
    aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (0 : ZMod p))) (L (aux_sym_138 p (1 : ZMod p))) y ∧
      aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (0 : ZMod p))) (L (aux_sym_138 p .infty)) y ∧
        aux_sym_6440.AuxNs5301 (L (aux_sym_138 p (1 : ZMod p))) (L (aux_sym_138 p .infty)) y := by
  rw [aux_sym_3539, aux_sym_8146, aux_sym_2753]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem aux_lem_14927 {M' : aux_sym_3844.{0} K} {L : OnePoint K → aux_sym_6424 M} {L' : OnePoint K → aux_sym_6424 M'} {y : aux_sym_6424 M} {y' : aux_sym_6424 M'}
    (h : ∀ s s', s ≠ s' → aux_sym_6440.AuxNs5301 (L (aux_sym_138 p s)) (L (aux_sym_138 p s')) y → aux_sym_6440.AuxNs5301 (L' (aux_sym_138 p s)) (L' (aux_sym_138 p s')) y')
    (k : auxDef_1809 L y) : auxDef_1809 L' y' := by
  rw [zmod_iff_lem_15 p] at k ⊢
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ aux_sym_3145 k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem nnreal_lem_34 (hM : M.aux_sym_127 = 1) {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (i : ℕ) :
    AuxNs1729 p (nnrealDef_230 L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => aux_lem_2349 hM ((aux_sym_138 p).injective.ne h) (hL.aux_sym_2786 s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ aux_decl_114 K, ∀ a, AuxStruct26.AuxNs457 (Set.range ((auxDef_14113 M).app Unit)) Unit
      ((aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ aux_decl_114 K, ∀ a,
      AuxStruct26.AuxNs457 {U | ∃ s a, U = (aux_sym_3447 M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 M v).step a) :=
    fun v _ a => .gen ⟨v, _, aux_sym_6440.aux_sym_10291 hc _ _⟩
  have e₁ : aux_sym_10283 p (aux_decl_114 K) L (aux_sym_138 p s) = L (aux_sym_138 p s) := hL.aux_sym_4357 s
  have e₂ : aux_sym_10283 p (aux_decl_114 K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 M v) (aux_sym_138 p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 M (aux_sym_138 p s) :=
    (nnreal_lem_3 p (aux_lem_24902 p hM) i).aux_sym_4357 s
  have e := aux_eq_lem_2309 p (aux_decl_114 K) _ _ (aux_sym_138 p s) (aux_eq_lem_2795 hM) hz hz'
  rw [aux_eq_lem_12801, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem aux_eq_lem_8382 {N P : aux_sym_3844.{0} K} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : ∀ A, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
    {ψ : N.toAuxStruct26.Hom P.toAuxStruct26} (hψ : ∀ A, aux_sym_6360 (M := P) (ψ.app Unit A) = aux_sym_6360 A) (A : M.Sub Unit) :
    aux_sym_6360 (M := P) ((ψ.comp φ).app Unit A) = aux_sym_6360 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem aux_eq_lem_6252 {N P : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (hφ) (ψ : N.toAuxStruct26.Hom P.toAuxStruct26) (hψ) (x : aux_sym_6424 M) :
    aux_decl_926 (ψ.comp φ) (aux_eq_lem_8382 hφ hψ) x = aux_decl_926 ψ hψ (aux_decl_926 φ hφ x) := aux_sym_6440.ext (funext fun _ => rfl)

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
  tail s A := ⟨(L s).aux_decl_133 A, (aux_sym_6440.of_nnreal_lem_371 _ _).mono (add_zero _).ge, le_rfl⟩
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
    rw [aux_eq_lem_6252 S.φ S.aux_sym_5413 (auxDef_14113 S.N) aux_eq_lem_1251]
    exact aux_lem_24457 S.mass ((aux_sym_138 p).injective.ne ne) (S.aux_sym_10049.aux_sym_2786 s s' ne) (S.aux_sym_10934 s s' y ne k)
  dist_le s := by
    rw [aux_eq_lem_6252 S.φ S.aux_sym_5413 (auxDef_14113 S.N) aux_eq_lem_1251]
    refine (dist_triangle _ (aux_decl_926 (auxDef_14113 S.N) aux_eq_lem_1251 (S.T s)) _).trans ?_
    rw [dist_comm, dist_eq_lem_136 S.mass, (aux_lem_16599 _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := aux_ne_lem_255 s
    refine ⟨aux_decl_926 (auxDef_14113 S.N) aux_eq_lem_1251 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • aux_sym_3447 S.N s,
      (AuxNs381.box (AuxNs381.aux_decl_211 _ _ _ hy) ((aux_lem_6903 _).smul _)).mono (by linarith), ?_⟩
    rw [nnrealDef_230, aux_sym_5591.dist_lem_19 ((aux_lem_6935 S.mass hs).smul _) (of_nnreal_lem_73 S.mass hs _ _) (of_nnreal_lem_73 S.mass hs _ _),
      (aux_lem_16599 _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [aux_eq_lem_469 S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def aux_sym_7837 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem aux_lt_lem_452 (i₀ n : ℕ) : 0 < aux_sym_7837 p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem aux_le_lem_3371 (i₀ n : ℕ) : 2 * aux_sym_7837 p i₀ (n + 1) ≤ aux_sym_7837 p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [aux_sym_7837, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem aux_nonempty_lem_107 (hM : M.aux_sym_127 = 1) (hL : AuxNs1729 p L) (i₀ n : ℕ) :
    Nonempty (AuxNs3481 p L (aux_sym_7837 p i₀ 0 - aux_sym_7837 p i₀ n) (measureDef_11 (aux_sym_7837 p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨AuxNs3481.aux_sym_256 hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := aux_le_lem_3371 (p := p) i₀ n
    exact ⟨S.aux_decl_289 (i₀ + n) (by simp only [aux_sym_7837] at h ⊢; linarith)⟩
end aux_sym_4249.aux_sym_1256.AuxNs5076

module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44
import Proofs.CombinatoricsGraph.MatrixLinearReductionNs2CoreArithmeticIff
import Proofs.MatrixLinear.MatrixLinearReductionNs2ReductionPolynomialRingsExis
import Proofs.MatrixLinear.MatrixLinearReductionNs2MatrixLinearNs2364

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section Digits
variable (p : ℕ)
def zmodZmodDef (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def zmodZmodDef_58 (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def zmodZmodDef_138 (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem zmod_eq_lem_494 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    zmodZmodDef p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [zmodZmodDef, ZMod.natCast_val, ZMod.castHom_apply]
private theorem nat_deg_exists_lem_2 : 0 < p := (Fact.out : p.Prime).pos
private theorem zmod_eq_lem_114 {j n : ℕ} (h : j ≤ n) (v : ℕ) : zmodZmodDef p j (v : ZMod (p ^ n)) = v := by
  rw [zmod_eq_lem_494 h, map_natCast]
private theorem zmod_eq_lem_336 (j : ℕ) {q : ℕ} (x : ZMod q) : (zmodZmodDef p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem zmod_eq_lem_98 (i : ℕ) {q : ℕ} (x : ZMod q) : (zmodZmodDef_58 p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem zmod_lt_lem_38 (j : ℕ) (x : ZMod (p ^ (j + 1))) : (zmodZmodDef_138 p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem zmod_eq_lem_1094 {i n : ℕ} (h : i < n) (v : ℕ) : zmodZmodDef_58 p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [zmodZmodDef_58, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem zmod_eq_lem_216 (j v : ℕ) : zmodZmodDef_138 p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [zmodZmodDef_138, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def zmodDef_342 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem bij_zmod_eq_lem_6 {n : ℕ} (x : ZMod (p ^ (n + 1))) : zmodZmodDef_58 p 0 x = zmodDef_342 p n x := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.natCast_val, zmodDef_342, ZMod.castHom_apply]
private theorem matrix_linear_eq_of_bij_lem {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem zmod_eq_of_inj_lem_22 (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [zmod_eq_lem_98, zmod_lt_lem_38, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem zmod_le_lem_42 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : zmodZmodDef p j (x + y) = zmodZmodDef p j x + zmodZmodDef p j y := by
  rw [zmod_eq_lem_494 h, zmod_eq_lem_494 h, zmod_eq_lem_494 h, map_add]
theorem zmod_le_lem_74 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : zmodZmodDef p j (x * y) = zmodZmodDef p j x * zmodZmodDef p j y := by
  rw [zmod_eq_lem_494 h, zmod_eq_lem_494 h, zmod_eq_lem_494 h, map_mul]
theorem zmod_eq_lem_752 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    zmodZmodDef p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := zmod_eq_lem_494 h x
theorem zmod_le_lem_66 {n : ℕ} (x : ZMod (p ^ n)) : zmodZmodDef p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem zmod_iff_lem_56 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : zmodZmodDef p i (zmodZmodDef p j x) = zmodZmodDef p i x :=
  zmod_eq_lem_114 h _
theorem zmod_iff_lem_40 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p j x = zmodZmodDef p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [zmod_eq_lem_494 h, zmod_eq_lem_494 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← zmod_eq_lem_494 h, zmodZmodDef, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem zmod_iff_lem_34 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (zmodZmodDef p j x) := by
  rw [zmod_eq_lem_494 h]
  exact hx.map _
theorem prime_zmod_iff_lem_2 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ zmodZmodDef_58 p 0 x ≠ 0 := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem zmod_eq_lem_558 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : zmodZmodDef_58 p i (zmodZmodDef p j x) = zmodZmodDef_58 p i x :=
  zmod_eq_lem_1094 h _
theorem zmod_eq_lem_1126 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : zmodZmodDef_58 p i (zmodZmodDef_138 p j x) = zmodZmodDef_58 p (i + 1) x := by
  rw [zmodZmodDef_58, zmod_lt_lem_38, Nat.div_div_eq_div_mul, ← pow_succ', zmodZmodDef_58]
theorem zmod_eq_lem_190 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : zmodZmodDef_58 p 0 (x + y) = zmodZmodDef_58 p 0 x + zmodZmodDef_58 p 0 y := by
  simp only [bij_zmod_eq_lem_6, map_add]
theorem zmod_le_lem_16 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : zmodZmodDef_58 p 0 (x * y) = zmodZmodDef_58 p 0 x * zmodZmodDef_58 p 0 y := by
  simp only [bij_zmod_eq_lem_6, map_mul]
theorem inj_zmod_eq_lem_18 {j n : ℕ} (h : j ≤ n) : CoreArithmeticNs118 (zmodZmodDef p j : ZMod (p ^ n) → _) := by
  rw [funext (zmod_eq_lem_494 h)]
  exact convex_measure_prop_of_surj_lem_8 (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem inj_zmod_eq_lem_4 (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodZmodDef_58 p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => zmod_eq_of_inj_lem_22 n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [zmod_eq_lem_1126, Fin.val_succ] using congrFun h i.succ
private theorem bij_zmod_eq_lem_10 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodZmodDef_58 p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨inj_zmod_eq_lem_4 n, by simp⟩
private theorem zmod_eq_of_bij_lem_8 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨zmod_eq_of_inj_lem_22 j, by simp [pow_succ']⟩
theorem zmod_eq_lem_1084 {i n : ℕ} (h : i < n) : CoreArithmeticNs118 (zmodZmodDef_58 p i : ZMod (p ^ n) → _) :=
  (matrix_linear_eq_of_bij_lem (bij_zmod_eq_lem_10 n)
    (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem bij_zmod_eq_lem_8 (j : ℕ) : CoreArithmeticNs118 (zmodZmodDef_138 p j) :=
  (matrix_linear_eq_of_bij_lem (zmod_eq_of_bij_lem_8 j)
    (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem bij_zmod_eq_lem_2 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodZmodDef_58 p i x :=
  bij_zmod_eq_lem_10 n
theorem zmod_exists_of_bij_lem (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x) :=
  zmod_eq_of_bij_lem_8 j
theorem zmod_eq_lem_78 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmodZmodDef_138 p j (x + y) = zmodZmodDef_138 p j x + zmodZmodDef_138 p j y + κ (zmodZmodDef_58 p 0 x) (zmodZmodDef_58 p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, zmod_eq_lem_216, split, Nat.mul_add_div nat_deg_exists_lem_2]
  simp [zmodZmodDef_138, zmod_eq_lem_98]
theorem zmod_eq_lem_720 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    zmodZmodDef_138 p j (β * x) = zmodZmodDef p j β * zmodZmodDef_138 p j x + κ (zmodZmodDef_58 p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, zmod_eq_lem_216, split, Nat.mul_add_div nat_deg_exists_lem_2, Nat.cast_add, Nat.cast_mul]
  simp only [zmodZmodDef, zmodZmodDef_138, zmod_eq_lem_98, pow_zero, Nat.div_one]
theorem matrix_linear_eq_of_zmod_lem_42 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    zmodZmodDef_138 p j (x + up p j y) = zmodZmodDef_138 p j x + y ∧ zmodZmodDef_58 p 0 (x + up p j y) = zmodZmodDef_58 p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, zmod_eq_lem_216, Nat.add_mul_div_left _ _ nat_deg_exists_lem_2, Nat.cast_add, ZMod.natCast_zmod_val, zmodZmodDef_138]
  · rw [cast, zmod_eq_lem_1094 j.succ_pos]
    simp [zmodZmodDef_58]
theorem sum_zmod_exists_lem (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (zmodZmodDef p j x) = p * x := by
  rw [up, zmod_eq_lem_336, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem sum_zmod_eq_lem_44 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      zmodZmodDef_58 p i (∑ α, a α * x α) = ∑ α, zmodZmodDef_58 p 0 (a α) * zmodZmodDef_58 p i (x α) + κ fun α => zmodZmodDef p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, zmod_eq_lem_1094 hi, split, Nat.mul_add_div (pow_pos nat_deg_exists_lem_2 i), Nat.cast_add, Nat.cast_sum]
  simp only [zmod_eq_lem_336, zmodZmodDef_58, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section WittSubspaceWeightsNs4
def MatrixLinearDigitsNs (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def MatrixLinearDigitsNs.ArtinGaloisNs846 {R : Type} [CommRing R] (g : MatrixLinearDigitsNs R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 {R : Type} [CommRing R] (g : MatrixLinearDigitsNs R) : ∀ᶠ n in atTop, MatrixLinearDigitsNs.ArtinGaloisNs846 g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n log_eventually_lem_8 matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨fun l hl => hN l (log_eventually_lem_8.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with sum_ne_zero_of_abs_lem | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 sum_ne_zero_of_abs_lem, hk⟩)).trans_lt matrix_linear_mem_of_mvpoly_poly_lem_134
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def sum_eq_lem_32 (a : ℕ →₀ ZMod q) : towerBound → ZMod q := fun ω => a.sum fun l c => c * artinGaloisDef_50 q (ι l) ω
def IsZmodLePred12 (n : ℕ) : Finset CombinatoricsGraphNs16 := (Finset.range n).image fun l => val_iff_lem_8 q (ι l)
private theorem matrix_linear_prop_of_zmod_lem_34 (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {n : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) :
    Renaming (MatrixLinearReductionNs2.arithmeticAction ι hq g.1) (IsZmodLePred12 q ι n) :=
  MatrixLinearReductionNs2.combinatorics_graph_eq_of_supp_zmod_lem ι hq (MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_130 ι hq g.1) (fun ω _ => MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_96 ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem zmod_le_lem_62 : ∃ ρ : MatrixLinearDigitsNs (ZMod q) →* convexMeasureDef_312, 2 ≤ q → ∀ g, (∀ a, convex_measure_eq_lem_1760 (ρ g) (sum_eq_lem_32 q ι a) = sum_eq_lem_32 q ι (g.1 a)) ∧
    ∀ n, MatrixLinearDigitsNs.ArtinGaloisNs846 g n → Renaming (ρ g).1 (IsZmodLePred12 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((MatrixLinearReductionNs2.arithmeticAction ι hq).comp (MatrixLinearDigitsNs (ZMod q)).subtype).codRestrict (SchemesCurvesNs400 CombinatoricsGraphNs16) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_130 ι hq g.1 ω a, fun n => matrix_linear_prop_of_zmod_lem_34 q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
    exact ⟨_, matrix_linear_prop_of_zmod_lem_34 q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def rho : MatrixLinearDigitsNs (ZMod q) →* convexMeasureDef_312 := (zmod_le_lem_62 q ι).choose
variable {q}
theorem zmod_le_lem_22 (hq : 2 ≤ q) (g : MatrixLinearDigitsNs (ZMod q)) (a) : convex_measure_eq_lem_1760 (rho q ι g) (sum_eq_lem_32 q ι a) = sum_eq_lem_32 q ι (g.1 a) :=
  ((zmod_le_lem_62 q ι).choose_spec hq g).1 a
theorem matrix_linear_eq_of_zmod_lem_96 (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {n} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) : Renaming (rho q ι g).1 (IsZmodLePred12 q ι n) :=
  ((zmod_le_lem_62 q ι).choose_spec hq g).2 n h
theorem matrix_linear_eq_lem_716 (l : ℕ) : sum_eq_lem_32 q ι (Finsupp.single l 1) = artinGaloisDef_50 q (ι l) :=
  funext fun ω => MatrixLinearReductionNs2.supp_zmod_mem_lem ι ω l
theorem zmod_eq_lem_1160 (a b) : sum_eq_lem_32 q ι (a + b) = fun ω => sum_eq_lem_32 q ι a ω + sum_eq_lem_32 q ι b ω :=
  funext fun ω => (MatrixLinearReductionNs2.ev q ι ω).map_add a b
theorem norm_eq_lem_112 (c : ZMod q) (a) : sum_eq_lem_32 q ι (c • a) = fun ω => c * sum_eq_lem_32 q ι a ω :=
  funext fun ω => (MatrixLinearReductionNs2.ev q ι ω).map_smul c a
theorem matrix_linear_prop_of_supp_zmod_lem_2 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (sum_eq_lem_32 q ι a) (IsZmodLePred12 q ι n : Set CombinatoricsGraphNs16) :=
  fun _ _ agree => MatrixLinearReductionNs2.combinatorics_graph_eq_of_supp_zmod_lem_2 ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem matrix_linear_eq_lem_3212 (hq : 2 ≤ q) (n : ℕ) : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 q ι n)).Is fun ω (l : Fin n) => artinGaloisDef_50 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (MatrixLinearReductionNs2.combinatorics_graph_iff_lem_426 hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (MatrixLinearReductionNs2.combinatorics_graph_iff_lem_426 hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem supp_eq_of_zmod_lem (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (rho q ι g).1 (s.image (fun l => val_iff_lem_8 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => val_iff_lem_8 q (ι l)) := by
  obtain ⟨n, hn⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  rw [← Finset.image_union]
  refine MatrixLinearReductionNs2.combinatorics_graph_eq_of_supp_zmod_lem ι hq (fun ω a => congrFun (zmod_le_lem_22 ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((matrix_linear_eq_of_zmod_lem_96 ι hq hn).core_arithmetic_eq_lem_90.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def zmodZmodDef_66 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (zmodZmodDef_58 p 0) (by simp [zmodZmodDef_58])
private theorem zmod_eq_zero_lem_80 (a : ℕ →₀ ZMod (p ^ (n + 1))) : zmodZmodDef_66 a = MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) a :=
  Finsupp.ext fun l => bij_zmod_eq_lem_6 (a l)
private theorem zmod_dvd_lem_10 {x : ZMod (p ^ (n + 1))} (h : zmodZmodDef_58 p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def IsConvexMeasureLePred100 (p n : ℕ) [Fact p.Prime] : MatrixLinearReductionNs2.MatrixLinearReductionNs (zmodDef_342 p n) where
  sec c := c.val
  prop_fld_1196 := by simp
  artin_galois_mem_lem_40 := by rw [ZMod.val_one, Nat.cast_one]
  prop_fld_1934 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zmod_dvd_lem_10 ((bij_zmod_eq_lem_6 x).trans h)
theorem surj_zmod_exists_lem : ∃ b : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))) →* MatrixLinearDigitsNs (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) ∧ ∀ h m, MatrixLinearDigitsNs.ArtinGaloisNs846 h m → ∃ g, b g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g m := by
  let b : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))) →* MatrixLinearDigitsNs (ZMod p) :=
    { toFun g := ⟨MatrixLinearReductionNs2.matrixLinearDef_544 (zmodDef_342 p n) g.1, g.2.mono fun l hl => by
        rw [MatrixLinearReductionNs2.matrix_linear_eq_lem_1120, MatrixLinearReductionNs2.matrix_linear_eq_lem_5188, LinearEquiv.coe_coe, hl, MatrixLinearReductionNs2.matrix_linear_eq_lem_5948, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (MatrixLinearReductionNs2.matrix_linear_eq_lem_7522 _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (MatrixLinearReductionNs2.matrix_linear_eq_lem_11698 _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, MatrixLinearDigitsNs.ArtinGaloisNs846 h m → MatrixLinearDigitsNs.ArtinGaloisNs846 g m := fun h => by
    obtain ⟨g, hg, col⟩ := (IsConvexMeasureLePred100 p n).polynomial_rings_prop_lem_1754 h.1 _ fun l => (IsConvexMeasureLePred100 p n).matrix_linear_eq_lem_10154 (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, MatrixLinearReductionNs2.MatrixLinearReductionNs.supp_subset_lem]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((IsConvexMeasureLePred100 p n).supp_exists_lem_18 _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [zmod_eq_zero_lem_80, zmod_eq_zero_lem_80]
  exact MatrixLinearReductionNs2.abs_eq_lem_310 _ g.1.toLinearMap a
private theorem zmod_eq_of_lin_indep_lem {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodZmodDef_66 (a i)) (i : σ ↪ ℕ) :
    ∃ g : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, log_eventually_lem_8, sum_ne_zero_of_abs_lem⟩ := MatrixLinearReductionNs2.matrix_linear_eventually_of_lin_indep_lem _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (IsConvexMeasureLePred100 p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (IsConvexMeasureLePred100 p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have core_arithmetic_eq_lem_15176 : ∀ l, MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [sum_ne_zero_of_abs_lem, zmod_eq_zero_lem_80, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, MatrixLinearReductionNs2.MatrixLinearReductionNs.matrix_linear_eq_lem_10154]
  obtain ⟨g, -, col⟩ := (IsConvexMeasureLePred100 p n).polynomial_rings_prop_lem_1754 g₀ v core_arithmetic_eq_lem_15176
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [log_eventually_lem_8, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, MatrixLinearReductionNs2.MatrixLinearReductionNs.supp_subset_lem]
private theorem matrix_linear_eq_of_zmod_lem_106 [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : MatrixLinearDigitsNs (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    MatrixLinearNs1134 fun ω α => sum_eq_lem_32 q ι (a α) ω := by
  convert (convex_measure_eq_lem_5760 hq (i.trans ι)).convex_measure_eq_lem_1760 (rho q ι g) using 1
  funext ω α
  rw [← h, ← zmod_le_lem_22 ι hq, matrix_linear_eq_lem_716]
  rfl
theorem zmod_eq_of_lin_indep_lem_2 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodZmodDef_66 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  zmod_eq_of_lin_indep_lem a h i
theorem matrix_linear_eq_of_lin_indep_zmod_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodZmodDef_66 (a i)) : MatrixLinearNs1134 fun ω α => sum_eq_lem_32 _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matrix_linear_eq_of_zmod_lem_106 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem matrix_linear_eq_of_lin_indep_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : MatrixLinearNs1134 fun ω α => sum_eq_lem_32 p ι (a α) ω := by
  obtain ⟨g, log_eventually_lem_8, hg⟩ := MatrixLinearReductionNs2.matrix_linear_eventually_of_lin_indep_lem a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matrix_linear_eq_of_zmod_lem_106 ι (Fact.out : p.Prime).two_le (g := ⟨g, log_eventually_lem_8⟩) hg
private theorem matrix_linear_prop_of_matrix_lem_104 {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem matrix_linear_prop_of_matrix_zmod_lem_10 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, zmodZmodDef_58 p 0 (g l l') = 0) : P g := by
  have h_step_hyp_37992 : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ zmodZmodDef_58 p 0 x = 0 := fun x => by rw [prime_zmod_iff_lem_2, not_not]
  have : IsLocalHom (zmodDef_342 p n) := ⟨fun x hx => (prime_zmod_iff_lem_2 x).2 ((bij_zmod_eq_lem_6 x).trans_ne hx.ne_zero)⟩
  have := (zmodDef_342 p n).domain_isLocalRing
  refine MatrixLinearReductionNs2.ConvexMeasureNs1152.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (h_step_hyp_37992 _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zmod_dvd_lem_10 ((h_step_hyp_37992 c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using matrix_linear_prop_of_matrix_lem_104 hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := matrix_linear_prop_of_matrix_lem_104 (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end WittSubspaceWeightsNs4

def absZmodDef_14 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def absZmodDef_26 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem matrix_linear_prop_of_zmod_lem_22 {p q : ℕ} [NeZero q] {E₁ E₂ : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) (mvpoly_poly_eq_lem_28 E₁ E₂) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₁ E₂) (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s) = e ∘ mvpoly_poly_eq_lem_28 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (convex_measure_eq_lem_4216 e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end PlacedTensorLiouville.MatrixLinearNs370

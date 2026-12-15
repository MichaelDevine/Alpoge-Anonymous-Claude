module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

import Proofs.CombinatoricsGraph.MatrixLinearReductionNs2CombinatoricsGraphIff

import Proofs.MatrixLinear.MatrixLinearReductionNs2ReductionPolynomialRingsExisPart2

import Proofs.MatrixLinear.MatrixLinearReductionNs2MatrixLinearNs2364Part2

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

private def zmodDef_342 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem bij_zmod_eq_lem_6 {n : ℕ} (x : ZMod (p ^ (n + 1))) : zmodZmodDef_58 p 0 x = zmodDef_342 p n x := by
  rw [zmodZmodDef_58, zmodDef_342, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem zmod_eq_lem_752 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    zmodZmodDef p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [zmodZmodDef, ZMod.natCast_val, ZMod.castHom_apply]

theorem zmod_le_lem_42 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p j (x + y) = zmodZmodDef p j x + zmodZmodDef p j y := by simp only [zmod_eq_lem_752 h, map_add]

theorem zmod_le_lem_74 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p j (x * y) = zmodZmodDef p j x * zmodZmodDef p j y := by simp only [zmod_eq_lem_752 h, map_mul]

theorem zmod_le_lem_66 {n : ℕ} (x : ZMod (p ^ n)) : zmodZmodDef p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem zmod_iff_lem_56 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    zmodZmodDef p i (zmodZmodDef p j x) = zmodZmodDef p i x := by
  simp only [zmod_eq_lem_752, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem zmod_iff_lem_40 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    zmodZmodDef p j x = zmodZmodDef p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [zmod_eq_lem_752 h, zmod_eq_lem_752 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem zmod_iff_lem_34 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (zmodZmodDef p j x) := by rw [zmod_eq_lem_752 h]; exact hx.map _

theorem prime_zmod_iff_lem_2 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ zmodZmodDef_58 p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, zmodZmodDef_58, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem zmod_eq_lem_558 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    zmodZmodDef_58 p i (zmodZmodDef p j x) = zmodZmodDef_58 p i x := by
  simp only [zmodZmodDef_58, zmodZmodDef, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem zmod_eq_lem_1126 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : zmodZmodDef_58 p i (zmodZmodDef_138 p j x) = zmodZmodDef_58 p (i + 1) x := by
  rw [zmodZmodDef_58, zmodZmodDef_58, zmodZmodDef_138, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem zmod_eq_lem_190 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodZmodDef_58 p 0 (x + y) = zmodZmodDef_58 p 0 x + zmodZmodDef_58 p 0 y := by simp [zmodZmodDef_58]

theorem zmod_le_lem_16 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodZmodDef_58 p 0 (x * y) = zmodZmodDef_58 p 0 x * zmodZmodDef_58 p 0 y := by simp [zmodZmodDef_58]

private theorem matrix_linear_prop_lem_1360 {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem inj_zmod_eq_lem_18 {j n : ℕ} (h : j ≤ n) : CoreArithmeticNs118 (zmodZmodDef p j : ZMod (p ^ n) → _) := by
  rw [show (zmodZmodDef p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (zmod_eq_lem_752 h)]
  exact convex_measure_prop_of_surj_lem_8 _ (ZMod.ringHom_surjective _)

theorem bij_zmod_eq_lem_2 (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodZmodDef_58 p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [zmodZmodDef_58, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem zmod_eq_lem_1084 {i n : ℕ} (h : i < n) : CoreArithmeticNs118 (zmodZmodDef_58 p i : ZMod (p ^ n) → _) :=
  matrix_linear_prop_lem_1360 (Equiv.ofBijective _ (bij_zmod_eq_lem_2 (p := p) n))
    (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem bij_zmod_eq_lem_8 (j : ℕ) : CoreArithmeticNs118 (zmodZmodDef_138 p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (bij_zmod_eq_lem_2 (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← zmod_eq_lem_1126] using congrArg (zmodZmodDef_58 p i) h1
  exact matrix_linear_prop_lem_1360 (Equiv.ofBijective _ hb)
    (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem prime_zmod_lt_lem : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] prime_zmod_lt_lem

private theorem zmod_eq_lem_1094 {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    zmodZmodDef_58 p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [zmodZmodDef_58, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem zmod_eq_lem_490 (j r h : ℕ) :
    zmodZmodDef_138 p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [zmodZmodDef_138, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem zmod_exists_of_bij_lem (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun matrixLinearDef_184 ↦ ⟨((matrixLinearDef_184.1.val + p * matrixLinearDef_184.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [zmod_eq_lem_490, zmod_eq_lem_1094 (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt matrixLinearDef_184.1)]
  simp

theorem zmod_eq_lem_78 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmodZmodDef_138 p j (x + y) = zmodZmodDef_138 p j x + zmodZmodDef_138 p j y + κ (zmodZmodDef_58 p 0 x) (zmodZmodDef_58 p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, zmod_eq_lem_490]
  simp only [zmodZmodDef_58, zmodZmodDef_138, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem zmod_eq_lem_720 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    zmodZmodDef_138 p j (β * x) = zmodZmodDef p j β * zmodZmodDef_138 p j x + κ (zmodZmodDef_58 p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [mvpoly_poly_tot_deg_le_lem_206, zmod_eq_lem_490]
  simp only [zmodZmodDef_58, zmodZmodDef_138, zmodZmodDef, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem matrix_linear_eq_of_zmod_lem_42 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    zmodZmodDef_138 p j (x + up p j y) = zmodZmodDef_138 p j x + y ∧ zmodZmodDef_58 p 0 (x + up p j y) = zmodZmodDef_58 p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, zmod_eq_lem_490, zmod_eq_lem_1094 (Nat.succ_pos j)]
  simp [zmodZmodDef_138, zmodZmodDef_58]

theorem sum_zmod_exists_lem (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (zmodZmodDef p j x) = p * x := by
  rw [up, zmodZmodDef, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem sum_zmod_eq_lem_44 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      zmodZmodDef_58 p i (∑ α, a α * x α) = ∑ α, zmodZmodDef_58 p 0 (a α) * zmodZmodDef_58 p i (x α) + κ fun α => zmodZmodDef p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, zmod_eq_lem_1094 hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [zmodZmodDef, zmodZmodDef_58, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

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
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with h_log_ne_zero_hyp | h_log_ne_zero_hyp
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 h_log_ne_zero_hyp))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l h_log_ne_zero_hyp] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def sum_eq_lem_32 (a : ℕ →₀ ZMod q) : towerBound → ZMod q := fun ω => a.sum fun l c => c * artinGaloisDef_50 q (ι l) ω

def IsZmodLePred12 (n : ℕ) : Finset CombinatoricsGraphNs16 := (Finset.range n).image fun l => val_iff_lem_8 q (ι l)

private theorem zmod_le_lem_54 (a : ℕ →₀ ZMod q) (ω : towerBound) : sum_eq_lem_32 q ι a ω = MatrixLinearReductionNs2.ev q ι ω a := by
  simp [sum_eq_lem_32, MatrixLinearReductionNs2.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem matrix_linear_prop_of_zmod_lem_12 (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {n : ℕ} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) :
    Renaming (MatrixLinearReductionNs2.arithmeticAction ι hq g.1) (IsZmodLePred12 q ι n) :=
  MatrixLinearReductionNs2.combinatorics_graph_eq_of_supp_zmod_lem ι hq (MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_130 ι hq g.1)
    (fun ω _ hn => MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_96 ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem zmod_le_lem_62 : ∃ ρ : MatrixLinearDigitsNs (ZMod q) →* convexMeasureDef_312, 2 ≤ q → ∀ g,
    (∀ a, convex_measure_eq_lem_1760 (ρ g) (sum_eq_lem_32 q ι a) = sum_eq_lem_32 q ι (g.1 a)) ∧
    ∀ n, MatrixLinearDigitsNs.ArtinGaloisNs846 g n → Renaming (ρ g).1 (IsZmodLePred12 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨MatrixLinearReductionNs2.arithmeticAction ι hq g.1, (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists.elim fun _ hn =>
      ⟨_, matrix_linear_prop_of_zmod_lem_12 q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => matrix_linear_prop_of_zmod_lem_12 q ι hq hn⟩⟩
    change sum_eq_lem_32 q ι a ((MatrixLinearReductionNs2.arithmeticAction ι hq g.1).symm ω) = _
    rw [zmod_le_lem_54, zmod_le_lem_54]
    exact MatrixLinearReductionNs2.combinatorics_graph_eq_of_zmod_lem_130 ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def rho : MatrixLinearDigitsNs (ZMod q) →* convexMeasureDef_312 := (zmod_le_lem_62 q ι).choose

variable {q}

theorem zmod_le_lem_22 (hq : 2 ≤ q) (g : MatrixLinearDigitsNs (ZMod q)) (a) :
    convex_measure_eq_lem_1760 (rho q ι g) (sum_eq_lem_32 q ι a) = sum_eq_lem_32 q ι (g.1 a) :=
  (Classical.choose_spec (zmod_le_lem_62 q ι) hq g).1 a

theorem matrix_linear_eq_of_zmod_lem_96 (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {n} (h : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) :
    Renaming (rho q ι g).1 (IsZmodLePred12 q ι n) :=
  (Classical.choose_spec (zmod_le_lem_62 q ι) hq g).2 n h

theorem matrix_linear_eq_lem_716 (l : ℕ) : sum_eq_lem_32 q ι (Finsupp.single l 1) = artinGaloisDef_50 q (ι l) :=
  funext fun _ => by simp [sum_eq_lem_32]

theorem zmod_eq_lem_1160 (a b) : sum_eq_lem_32 q ι (a + b) = fun ω => sum_eq_lem_32 q ι a ω + sum_eq_lem_32 q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem norm_eq_lem_112 (c : ZMod q) (a) : sum_eq_lem_32 q ι (c • a) = fun ω => c * sum_eq_lem_32 q ι a ω :=
  funext fun _ => by simp [sum_eq_lem_32, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem matrix_linear_prop_of_supp_zmod_lem_2 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (sum_eq_lem_32 q ι a) (IsZmodLePred12 q ι n : Set CombinatoricsGraphNs16) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [artinGaloisDef_50, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem matrix_linear_eq_lem_3212 (hq : 2 ≤ q) (n : ℕ) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 q ι n)).Is fun ω (l : Fin n) => artinGaloisDef_50 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, WittSubspaceNs122.polynomialRingsDef_42, ConvexMeasureNs106.move, Setoid.comap_rel, PlacedTensorLiouville.coreArithmeticDef_826, Setoid.ker_def]
  simp only [WittSubspaceNs122.core_arithmetic_le_lem_6, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (MatrixLinearReductionNs2.combinatorics_graph_iff_lem_426 hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (MatrixLinearReductionNs2.combinatorics_graph_iff_lem_426 hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem supp_eq_of_zmod_lem (hq : 2 ≤ q) {g : MatrixLinearDigitsNs (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (rho q ι g).1 (s.image (fun l => val_iff_lem_8 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => val_iff_lem_8 q (ι l)) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω a, MatrixLinearReductionNs2.ev q ι ((rho q ι g).val.symm ω) a =
      MatrixLinearReductionNs2.ev q ι ω (g.val a) := fun ω a => by
    simpa [MatrixLinearReductionNs2.ev, sum_eq_lem_32, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (zmod_le_lem_22 ι hq g a) ω
  have h_prod_mem_hyp_4 : ∀ ω (n : CombinatoricsGraphNs16), (∀ l, val_iff_lem_8 q (ι l) ≠ n) → (rho q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((matrix_linear_eq_of_zmod_lem_96 ι hq hN).1 ((rho q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine MatrixLinearReductionNs2.combinatorics_graph_eq_of_supp_zmod_lem ι hq matrix_linear_eq_of_mvpoly_poly_lem_12 h_prod_mem_hyp_4
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def zmodZmodDef_66 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (zmodZmodDef_58 p 0) (by simp [zmodZmodDef_58])

private theorem zmod_dvd_lem_10 {x : ZMod (p ^ (n + 1))} (h : zmodZmodDef_58 p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def IsConvexMeasureLePred100 (p n : ℕ) [Fact p.Prime] : MatrixLinearReductionNs2.MatrixLinearReductionNs (zmodDef_342 p n) where
  sec c := c.val
  prop_fld_1196 := by simp
  artin_galois_mem_lem_40 := by rw [ZMod.val_one, Nat.cast_one]
  prop_fld_1934 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zmod_dvd_lem_10 ((bij_zmod_eq_lem_6 x).trans h)

private theorem surj_zmod_exists_lem_2 (a : ℕ →₀ ZMod (p ^ (n + 1))) : zmodZmodDef_66 a = MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) a :=
  Finsupp.ext fun k => by
    simp only [zmodZmodDef_66, MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102, Finsupp.mapRange_apply]; exact bij_zmod_eq_lem_6 _

theorem surj_zmod_exists_lem : ∃ b : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))) →* MatrixLinearDigitsNs (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) ∧ ∀ h m, MatrixLinearDigitsNs.ArtinGaloisNs846 h m → ∃ g, b g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      MatrixLinearReductionNs2.matrixLinearDef_544 (zmodDef_342 p n) g (MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) a) =
        MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) (g a) := MatrixLinearReductionNs2.abs_eq_lem_310 _ _ a
  have schemes_curves_eq_lem_3492 {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) a) = e' (MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (IsConvexMeasureLePred100 p n).matrix_linear_eq_lem_10154 z]; exact h _
  let b : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))) →* MatrixLinearDigitsNs (ZMod p) :=
    { toFun := fun g => ⟨MatrixLinearReductionNs2.matrixLinearDef_544 (zmodDef_342 p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, MatrixLinearReductionNs2.matrix_linear_eq_lem_5948, map_one] at this⟩
      map_one' := Subtype.ext (schemes_curves_eq_lem_3492 fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (schemes_curves_eq_lem_3492 fun a => by
        show MatrixLinearReductionNs2.matrixLinearDef_544 _ (g.1 * g'.1) _ = MatrixLinearReductionNs2.matrixLinearDef_544 _ g.1 (MatrixLinearReductionNs2.matrixLinearDef_544 _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, MatrixLinearDigitsNs.ArtinGaloisNs846 h m → ∃ g, b g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g m := by
    intro h m hm
    obtain ⟨g, hg, core_arithmetic_eq_lem_15176⟩ := (IsConvexMeasureLePred100 p n).polynomial_rings_prop_lem_1754 h.1 (fun k => if k < m then
      (IsConvexMeasureLePred100 p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (IsConvexMeasureLePred100 p n).matrix_linear_eq_lem_10154 _
        · rw [MatrixLinearReductionNs2.matrix_linear_eq_lem_5948, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [core_arithmetic_eq_lem_15176, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [core_arithmetic_eq_lem_15176]; simp only [hl, ↓reduceIte]; exact ((IsConvexMeasureLePred100 p n).supp_exists_lem_18 _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [surj_zmod_exists_lem_2, surj_zmod_exists_lem_2]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem zmod_eq_of_lin_indep_lem_2 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodZmodDef_66 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : MatrixLinearDigitsNs (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', matrix_linear_eq_of_mvpoly_poly_lem_12, hh⟩ := MatrixLinearReductionNs2.matrix_linear_eventually_of_lin_indep_lem (fun l => zmodZmodDef_66 (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (IsConvexMeasureLePred100 p n).lift (h' (Finsupp.single k 1))
  have core_arithmetic_eq_lem_15176 : ∀ k, MatrixLinearReductionNs2.IsPolynomialRingsExistsPred102 (zmodDef_342 p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← surj_zmod_exists_lem_2, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, MatrixLinearReductionNs2.MatrixLinearReductionNs.matrix_linear_eq_lem_10154]
  obtain ⟨g, -, hg⟩ := MatrixLinearReductionNs2.MatrixLinearReductionNs.polynomial_rings_prop_lem_1754 (IsConvexMeasureLePred100 p n) h' v core_arithmetic_eq_lem_15176
  have h_norm_le_hyp_172 : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (matrix_linear_eq_of_mvpoly_poly_lem_12.and h_norm_le_hyp_172).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, MatrixLinearReductionNs2.MatrixLinearReductionNs.supp_subset_lem]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem matrix_linear_eq_of_card_zmod_lem (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : MatrixLinearDigitsNs (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    MatrixLinearNs1134 fun ω α => sum_eq_lem_32 q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert MatrixLinearNs1134.convex_measure_eq_lem_1760 (convex_measure_eq_lem_5760 (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (rho q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← zmod_le_lem_22 ι hq, matrix_linear_eq_lem_716]
  simp

theorem matrix_linear_eq_of_lin_indep_zmod_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodZmodDef_66 (a i)) : MatrixLinearNs1134 fun ω α => sum_eq_lem_32 _ ι (a α) ω :=
  matrix_linear_eq_of_card_zmod_lem ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (zmod_eq_of_lin_indep_lem_2 _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem matrix_linear_eq_of_lin_indep_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : MatrixLinearNs1134 fun ω α => sum_eq_lem_32 p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine matrix_linear_eq_of_card_zmod_lem ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, matrix_linear_eq_of_mvpoly_poly_lem_12, hh⟩ := MatrixLinearReductionNs2.matrix_linear_eventually_of_lin_indep_lem (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, matrix_linear_eq_of_mvpoly_poly_lem_12⟩, hh⟩

theorem matrix_linear_prop_of_matrix_zmod_lem_10 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, zmodZmodDef_58 p 0 (g l l') = 0) : P g := by
  have h_eq_hyp_2426 (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ zmodZmodDef_58 p 0 x = 0 := by rw [prime_zmod_iff_lem_2, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, h_eq_hyp_2426] at ha hb ⊢
    rw [zmod_eq_lem_190, ha, hb, add_zero]
  refine MatrixLinearReductionNs2.ConvexMeasureNs1152.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (h_eq_hyp_2426 _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases polynomial_rings_eq_lem_5442 : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := zmod_dvd_lem_10 ((h_eq_hyp_2426 c).1 (hc.2 polynomial_rings_eq_lem_5442.1 polynomial_rings_eq_lem_5442.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end WittSubspaceWeightsNs4

def absZmodDef_14 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def absZmodDef_26 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def absZmodDef_10 {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem matrix_linear_prop_of_zmod_lem_22 {p q : ℕ} [NeZero q] {E₁ E₂ : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (s : OnePoint (ZMod p)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) (mvpoly_poly_eq_lem_28 E₁ E₂) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₁ E₂) (mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s)) := by
  rw [show mvpoly_poly_eq_lem_28 (absZmodDef_14 E₁ E₂ s) (absZmodDef_26 E₁ E₂ s) = fun ω => absZmodDef_10 s (mvpoly_poly_eq_lem_28 E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h _, fun _ _ => congrArg _,
    fun _ _ hω => (absZmodDef_10 s).injective hω⟩

end PlacedTensorLiouville.MatrixLinearNs370

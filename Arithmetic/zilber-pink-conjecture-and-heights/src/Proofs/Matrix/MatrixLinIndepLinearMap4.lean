module

public import Proofs.General.AuxModule58

import Proofs.LinearMap.LinearMapZmodFinsetEq

import Proofs.Submodule.SubmoduleLinIndepLinearMap8

import Proofs.Matrix.MatrixIdealLocalRing2

@[expose] public section

open Filter

open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace aux_sym_4249.aux_sym_1256

section Digits

variable (p : ℕ)

def aux_sym_27 (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

def aux_sym_1611 (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

def aux_sym_5456 (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

private def aux_sym_9287 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem eq_of_zmod_lem_220 {n : ℕ} (x : ZMod (p ^ (n + 1))) : aux_sym_1611 p 0 x = aux_sym_9287 p n x := by
  rw [aux_sym_1611, aux_sym_9287, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem zmod_eq_lem_170 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    aux_sym_27 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [aux_sym_27, ZMod.natCast_val, ZMod.castHom_apply]

theorem aux_sym_3771 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p j (x + y) = aux_sym_27 p j x + aux_sym_27 p j y := by simp only [zmod_eq_lem_170 h, map_add]

theorem aux_sym_6601 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p j (x * y) = aux_sym_27 p j x * aux_sym_27 p j y := by simp only [zmod_eq_lem_170 h, map_mul]

theorem eq_of_zmod_lem_193 {n : ℕ} (x : ZMod (p ^ n)) : aux_sym_27 p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem aux_sym_7056 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    aux_sym_27 p i (aux_sym_27 p j x) = aux_sym_27 p i x := by
  simp only [zmod_eq_lem_170, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem aux_iff_lem_1135 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p j x = aux_sym_27 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [zmod_eq_lem_170 h, zmod_eq_lem_170 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem of_zmod_lem_94 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (aux_sym_27 p j x) := by rw [zmod_eq_lem_170 h]; exact hx.map _

theorem aux_sym_8872 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ aux_sym_1611 p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, aux_sym_1611, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem eq_of_zmod_lem_174 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    aux_sym_1611 p i (aux_sym_27 p j x) = aux_sym_1611 p i x := by
  simp only [aux_sym_1611, aux_sym_27, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem aux_sym_10377 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : aux_sym_1611 p i (aux_sym_5456 p j x) = aux_sym_1611 p (i + 1) x := by
  rw [aux_sym_1611, aux_sym_1611, aux_sym_5456, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem aux_sym_1907 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    aux_sym_1611 p 0 (x + y) = aux_sym_1611 p 0 x + aux_sym_1611 p 0 y := by simp [aux_sym_1611]

theorem aux_sym_2518 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    aux_sym_1611 p 0 (x * y) = aux_sym_1611 p 0 x * aux_sym_1611 p 0 y := by simp [aux_sym_1611]

private theorem aux_lem_18635 {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : AuxNs234 f) : AuxNs234 (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem zmod_lem_146 {j n : ℕ} (h : j ≤ n) : AuxNs234 (aux_sym_27 p j : ZMod (p ^ n) → _) := by
  rw [show (aux_sym_27 p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (zmod_eq_lem_170 h)]
  exact aux_lem_30302 _ (ZMod.ringHom_surjective _)

theorem zmod_bijective_lem_5 (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => aux_sym_1611 p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [aux_sym_1611, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem zmod_lem_154 {i n : ℕ} (h : i < n) : AuxNs234 (aux_sym_1611 p i : ZMod (p ^ n) → _) :=
  aux_lem_18635 (Equiv.ofBijective _ (zmod_bijective_lem_5 (p := p) n))
    (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem aux_lem_21441 (j : ℕ) : AuxNs234 (aux_sym_5456 p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p 0 x, aux_sym_5456 p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (zmod_bijective_lem_5 (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← aux_sym_10377] using congrArg (aux_sym_1611 p i) h1
  exact aux_lem_18635 (Equiv.ofBijective _ hb)
    (aux_lem_30302 (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem aux_lem_26370 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] aux_lem_26370

private theorem zmod_eq_lem_244 {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    aux_sym_1611 p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [aux_sym_1611, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem zmod_eq_lem_108 (j r h : ℕ) :
    aux_sym_5456 p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [aux_sym_5456, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem zmod_bijective_lem_7 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p 0 x, aux_sym_5456 p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun aux_sym_1303 ↦ ⟨((aux_sym_1303.1.val + p * aux_sym_1303.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [zmod_eq_lem_108, zmod_eq_lem_244 (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt aux_sym_1303.1)]
  simp

theorem zmod_eq_lem_19 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    aux_sym_5456 p j (x + y) = aux_sym_5456 p j x + aux_sym_5456 p j y + κ (aux_sym_1611 p 0 x) (aux_sym_1611 p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, zmod_eq_lem_108]
  simp only [aux_sym_1611, aux_sym_5456, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem zmod_eq_lem_162 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    aux_sym_5456 p j (β * x) = aux_sym_27 p j β * aux_sym_5456 p j x + κ (aux_sym_1611 p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have aux_sym_8200 : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [aux_sym_8200, zmod_eq_lem_108]
  simp only [aux_sym_1611, aux_sym_5456, aux_sym_27, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem aux_sym_2557 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    aux_sym_5456 p j (x + up p j y) = aux_sym_5456 p j x + y ∧ aux_sym_1611 p 0 (x + up p j y) = aux_sym_1611 p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, zmod_eq_lem_108, zmod_eq_lem_244 (Nat.succ_pos j)]
  simp [aux_sym_5456, aux_sym_1611]

theorem aux_sym_4322 (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (aux_sym_27 p j x) = p * x := by
  rw [up, aux_sym_27, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem zmod_sum_eq_lem_14 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      aux_sym_1611 p i (∑ α, a α * x α) = ∑ α, aux_sym_1611 p 0 (a α) * aux_sym_1611 p i (x α) + κ fun α => aux_sym_27 p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, zmod_eq_lem_244 hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [aux_sym_27, aux_sym_1611, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

end Digits

section AuxNs5246

def AuxNs4788 (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _

def AuxNs4788.AuxStruct101 {R : Type} [CommRing R] (g : AuxNs4788 R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

theorem AuxNs4788.eventually_filter_lem_39 {R : Type} [CommRing R] (g : AuxNs4788 R) : ∀ᶠ n in atTop, AuxNs4788.AuxStruct101 g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with h_step_8977 | h_step_8977
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 h_step_8977))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l h_step_8977] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def aux_sym_198 (a : ℕ →₀ ZMod q) : aux_sym_1797 → ZMod q := fun ω => a.sum fun l c => c * aux_sym_271 q (ι l) ω

def finsetDef_233 (n : ℕ) : Finset aux_sym_247 := (Finset.range n).image fun l => aux_sym_225 q (ι l)

private theorem eq_of_zmod_lem_158 (a : ℕ →₀ ZMod q) (ω : aux_sym_1797) : aux_sym_198 q ι a ω = AuxNs6756.ev q ι ω a := by
  simp [aux_sym_198, AuxNs6756.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem of_zmod_lem_80 (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {n : ℕ} (h : AuxNs4788.AuxStruct101 g n) :
    Renaming (AuxNs6756.aux_sym_47 ι hq g.1) (finsetDef_233 q ι n) :=
  AuxNs6756.of_zmod_finset_lem_11 ι hq (AuxNs6756.eq_of_linear_map_zmod_lem_3 ι hq g.1)
    (fun ω _ hn => AuxNs6756.eq_of_linear_map_zmod_lem_2 ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem aux_lem_16549 : ∃ ρ : AuxNs4788 (ZMod q) →* auxDef_4947, 2 ≤ q → ∀ g,
    (∀ a, aux_decl_574 (ρ g) (aux_sym_198 q ι a) = aux_sym_198 q ι (g.1 a)) ∧
    ∀ n, AuxNs4788.AuxStruct101 g n → Renaming (ρ g).1 (finsetDef_233 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨AuxNs6756.aux_sym_47 ι hq g.1, (AuxNs4788.eventually_filter_lem_39 g).exists.elim fun _ hn =>
      ⟨_, of_zmod_lem_80 q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => of_zmod_lem_80 q ι hq hn⟩⟩
    change aux_sym_198 q ι a ((AuxNs6756.aux_sym_47 ι hq g.1).symm ω) = _
    rw [eq_of_zmod_lem_158, eq_of_zmod_lem_158]
    exact AuxNs6756.eq_of_linear_map_zmod_lem_3 ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def aux_sym_7793 : AuxNs4788 (ZMod q) →* auxDef_4947 := (aux_lem_16549 q ι).choose

variable {q}

theorem eq_of_zmod_lem_98 (hq : 2 ≤ q) (g : AuxNs4788 (ZMod q)) (a) :
    aux_decl_574 (aux_sym_7793 q ι g) (aux_sym_198 q ι a) = aux_sym_198 q ι (g.1 a) :=
  (Classical.choose_spec (aux_lem_16549 q ι) hq g).1 a

theorem of_zmod_lem_116 (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {n} (h : AuxNs4788.AuxStruct101 g n) :
    Renaming (aux_sym_7793 q ι g).1 (finsetDef_233 q ι n) :=
  (Classical.choose_spec (aux_lem_16549 q ι) hq g).2 n h

theorem finsupp_eq_lem_8 (l : ℕ) : aux_sym_198 q ι (Finsupp.single l 1) = aux_sym_271 q (ι l) :=
  funext fun _ => by simp [aux_sym_198]

theorem aux_lem_32335 (a b) : aux_sym_198 q ι (a + b) = fun ω => aux_sym_198 q ι a ω + aux_sym_198 q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem aux_eq_lem_4425 (c : ZMod q) (a) : aux_sym_198 q ι (c • a) = fun ω => c * aux_sym_198 q ι a ω :=
  funext fun _ => by simp [aux_sym_198, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem of_zmod_finset_lem_26 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (aux_sym_198 q ι a) (finsetDef_233 q ι n : Set aux_sym_247) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [aux_sym_271, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem aux_lem_7689 (hq : 2 ≤ q) (n : ℕ) :
    (aux_sym_788.aux_decl_51 (finsetDef_233 q ι n)).Is fun ω (l : Fin n) => aux_sym_271 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, aux_sym_788.aux_sym_353, aux_sym_384.move, Setoid.comap_rel, aux_sym_4249.aux_sym_3124, Setoid.ker_def]
  simp only [aux_sym_788.aux_decl_51, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (AuxNs6756.aux_iff_lem_1797 hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (AuxNs6756.aux_iff_lem_1797 hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem finsupp_i_union_of_zmod_lem (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (aux_sym_7793 q ι g).1 (s.image (fun l => aux_sym_225 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => aux_sym_225 q (ι l)) := by
  have aux_sym_398 : ∀ ω a, AuxNs6756.ev q ι ((aux_sym_7793 q ι g).val.symm ω) a =
      AuxNs6756.ev q ι ω (g.val a) := fun ω a => by
    simpa [AuxNs6756.ev, aux_sym_198, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (eq_of_zmod_lem_98 ι hq g a) ω
  have h_step_12352 : ∀ ω (n : aux_sym_247), (∀ l, aux_sym_225 q (ι l) ≠ n) → (aux_sym_7793 q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((of_zmod_lem_116 ι hq hN).1 ((aux_sym_7793 q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine AuxNs6756.of_zmod_finset_lem_11 ι hq aux_sym_398 h_step_12352
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def zmodDef_53 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (aux_sym_1611 p 0) (by simp [aux_sym_1611])

private theorem zmod_lem_77 {x : ZMod (p ^ (n + 1))} (h : aux_sym_1611 p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [aux_sym_1611, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def aux_sym_8070 (p n : ℕ) [Fact p.Prime] : AuxNs6756.AuxNs5263 (aux_sym_9287 p n) where
  sec c := c.val
  fld_1523 := by simp
  aux_sym_511 := by rw [ZMod.val_one, Nat.cast_one]
  fld_2428 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zmod_lem_77 ((eq_of_zmod_lem_220 x).trans h)

private theorem eq_of_zmod_lem_62 (a : ℕ →₀ ZMod (p ^ (n + 1))) : zmodDef_53 a = AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) a :=
  Finsupp.ext fun k => by
    simp only [zmodDef_53, AuxNs6756.aux_sym_2528, Finsupp.mapRange_apply]; exact eq_of_zmod_lem_220 _

theorem zmod_eq_lem_14 : ∃ b : AuxNs4788 (ZMod (p ^ (n + 1))) →* AuxNs4788 (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (zmodDef_53 a) = zmodDef_53 (g.1 a)) ∧ ∀ h m, AuxNs4788.AuxStruct101 h m → ∃ g, b g = h ∧ AuxNs4788.AuxStruct101 g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      AuxNs6756.auxDef_4781 (aux_sym_9287 p n) g (AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) a) =
        AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) (g a) := AuxNs6756.aux_eq_lem_3173 _ _ a
  have aux_sym_9549 {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) a) = e' (AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (aux_sym_8070 p n).aux_eq_lem_11972 z]; exact h _
  let b : AuxNs4788 (ZMod (p ^ (n + 1))) →* AuxNs4788 (ZMod p) :=
    { toFun := fun g => ⟨AuxNs6756.auxDef_4781 (aux_sym_9287 p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, AuxNs6756.aux_eq_lem_6980, map_one] at this⟩
      map_one' := Subtype.ext (aux_sym_9549 fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (aux_sym_9549 fun a => by
        show AuxNs6756.auxDef_4781 _ (g.1 * g'.1) _ = AuxNs6756.auxDef_4781 _ g.1 (AuxNs6756.auxDef_4781 _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, AuxNs4788.AuxStruct101 h m → ∃ g, b g = h ∧ AuxNs4788.AuxStruct101 g m := by
    intro h m hm
    obtain ⟨g, hg, aux_sym_6589⟩ := (aux_sym_8070 p n).aux_lem_29120 h.1 (fun k => if k < m then
      (aux_sym_8070 p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (aux_sym_8070 p n).aux_eq_lem_11972 _
        · rw [AuxNs6756.aux_eq_lem_6980, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [aux_sym_6589, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [aux_sym_6589]; simp only [hl, ↓reduceIte]; exact ((aux_sym_8070 p n).aux_subset_lem_86 _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [eq_of_zmod_lem_62, eq_of_zmod_lem_62]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (AuxNs4788.eventually_filter_lem_39 h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem aux_lem_30523 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodDef_53 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : AuxNs4788 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', aux_sym_398, hh⟩ := AuxNs6756.linear_map_eventually_eq_of_lin_indep_lem (fun l => zmodDef_53 (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (aux_sym_8070 p n).lift (h' (Finsupp.single k 1))
  have aux_sym_6589 : ∀ k, AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← eq_of_zmod_lem_62, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, AuxNs6756.AuxNs5263.aux_eq_lem_11972]
  obtain ⟨g, -, hg⟩ := AuxNs6756.AuxNs5263.aux_lem_29120 (aux_sym_8070 p n) h' v aux_sym_6589
  have h_step_54295 : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (aux_sym_398.and h_step_54295).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, AuxNs6756.AuxNs5263.aux_eq_lem_41]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem of_zmod_card_lem_2 (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : AuxNs4788 (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    AuxNs2909 fun ω α => aux_sym_198 q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert AuxNs2909.aux_decl_574 (aux_lem_25377 (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (aux_sym_7793 q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← eq_of_zmod_lem_98 ι hq, finsupp_eq_lem_8]
  simp

theorem of_lin_indep_zmod_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodDef_53 (a i)) : AuxNs2909 fun ω α => aux_sym_198 _ ι (a α) ω :=
  of_zmod_card_lem_2 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (aux_lem_30523 _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem of_lin_indep_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : AuxNs2909 fun ω α => aux_sym_198 p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine of_zmod_card_lem_2 ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, aux_sym_398, hh⟩ := AuxNs6756.linear_map_eventually_eq_of_lin_indep_lem (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, aux_sym_398⟩, hh⟩

theorem of_matrix_zmod_lem_18 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, aux_sym_1611 p 0 (g l l') = 0) : P g := by
  have h_step_13830 (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ aux_sym_1611 p 0 x = 0 := by rw [aux_sym_8872, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, h_step_13830] at ha hb ⊢
    rw [aux_sym_1907, ha, hb, add_zero]
  refine AuxNs6756.AuxNs3684.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (h_step_13830 _).2 (hs l hl l' hl')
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
  by_cases aux_sym_8119 : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := zmod_lem_77 ((h_step_13830 c).1 (hc.2 aux_sym_8119.1 aux_sym_8119.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end AuxNs5246

def aux_sym_4010 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def aux_sym_8286 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def zmodDef_92 {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem aux_lem_14401 {p q : ℕ} [NeZero q] {E₁ E₂ : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 E₁ E₂))
    (s : OnePoint (ZMod p)) :
    AuxNs2909 (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) ∧
      auxDef_10189 (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) (aux_sym_352 E₁ E₂) ∧
      auxDef_10189 (aux_sym_352 E₁ E₂) (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) := by
  rw [show aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s) = fun ω => zmodDef_92 s (aux_sym_352 E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨aux_sym_1069.aux_lem_17925 h _, fun _ _ => congrArg _,
    fun _ _ hω => (zmodDef_92 s).injective hω⟩

end aux_sym_4249.aux_sym_1256

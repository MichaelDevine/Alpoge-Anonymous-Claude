module

public import Proofs.General.AuxModule58
import Proofs.LinearMap.LinearMapZmodFinsetIff
import Proofs.Submodule.SubmoduleLinIndepLinearMap
import Proofs.Matrix.MatrixIdealLocalRing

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
private theorem zmod_eq_lem_111 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    aux_sym_27 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [aux_sym_27, ZMod.natCast_val, ZMod.castHom_apply]
private theorem aux_sym_233 : 0 < p := (Fact.out : p.Prime).pos
private theorem zmod_eq_lem_31 {j n : ℕ} (h : j ≤ n) (v : ℕ) : aux_sym_27 p j (v : ZMod (p ^ n)) = v := by
  rw [zmod_eq_lem_111 h, map_natCast]
private theorem aux_eq_lem_4768 (j : ℕ) {q : ℕ} (x : ZMod q) : (aux_sym_27 p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem eq_of_zmod_lem_27 (i : ℕ) {q : ℕ} (x : ZMod q) : (aux_sym_1611 p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem eq_of_zmod_lem_264 (j : ℕ) (x : ZMod (p ^ (j + 1))) : (aux_sym_5456 p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem zmod_eq_lem_244 {i n : ℕ} (h : i < n) (v : ℕ) : aux_sym_1611 p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [aux_sym_1611, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem zmod_eq_lem_50 (j v : ℕ) : aux_sym_5456 p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [aux_sym_5456, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def aux_sym_9287 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem eq_of_zmod_lem_220 {n : ℕ} (x : ZMod (p ^ (n + 1))) : aux_sym_1611 p 0 x = aux_sym_9287 p n x := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, ZMod.natCast_val, aux_sym_9287, ZMod.castHom_apply]
private theorem aux_lem_11283 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : AuxNs234 f) : AuxNs234 fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem zmod_injective_lem_12 (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p 0 x, aux_sym_5456 p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [eq_of_zmod_lem_27, eq_of_zmod_lem_264, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem aux_sym_3771 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : aux_sym_27 p j (x + y) = aux_sym_27 p j x + aux_sym_27 p j y := by
  rw [zmod_eq_lem_111 h, zmod_eq_lem_111 h, zmod_eq_lem_111 h, map_add]
theorem aux_sym_6601 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : aux_sym_27 p j (x * y) = aux_sym_27 p j x * aux_sym_27 p j y := by
  rw [zmod_eq_lem_111 h, zmod_eq_lem_111 h, zmod_eq_lem_111 h, map_mul]
theorem zmod_eq_lem_170 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    aux_sym_27 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := zmod_eq_lem_111 h x
theorem eq_of_zmod_lem_193 {n : ℕ} (x : ZMod (p ^ n)) : aux_sym_27 p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem aux_sym_7056 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : aux_sym_27 p i (aux_sym_27 p j x) = aux_sym_27 p i x :=
  zmod_eq_lem_31 h _
theorem aux_iff_lem_1135 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p j x = aux_sym_27 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [zmod_eq_lem_111 h, zmod_eq_lem_111 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← zmod_eq_lem_111 h, aux_sym_27, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem of_zmod_lem_94 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (aux_sym_27 p j x) := by
  rw [zmod_eq_lem_111 h]
  exact hx.map _
theorem aux_sym_8872 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ aux_sym_1611 p 0 x ≠ 0 := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem eq_of_zmod_lem_174 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : aux_sym_1611 p i (aux_sym_27 p j x) = aux_sym_1611 p i x :=
  zmod_eq_lem_244 h _
theorem aux_sym_10377 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : aux_sym_1611 p i (aux_sym_5456 p j x) = aux_sym_1611 p (i + 1) x := by
  rw [aux_sym_1611, eq_of_zmod_lem_264, Nat.div_div_eq_div_mul, ← pow_succ', aux_sym_1611]
theorem aux_sym_1907 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : aux_sym_1611 p 0 (x + y) = aux_sym_1611 p 0 x + aux_sym_1611 p 0 y := by
  simp only [eq_of_zmod_lem_220, map_add]
theorem aux_sym_2518 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : aux_sym_1611 p 0 (x * y) = aux_sym_1611 p 0 x * aux_sym_1611 p 0 y := by
  simp only [eq_of_zmod_lem_220, map_mul]
theorem zmod_lem_146 {j n : ℕ} (h : j ≤ n) : AuxNs234 (aux_sym_27 p j : ZMod (p ^ n) → _) := by
  rw [funext (zmod_eq_lem_111 h)]
  exact aux_lem_30302 (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem zmod_injective_lem_5 (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => aux_sym_1611 p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => zmod_injective_lem_12 n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [aux_sym_10377, Fin.val_succ] using congrFun h i.succ
private theorem zmod_bijective_lem_11 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => aux_sym_1611 p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨zmod_injective_lem_5 n, by simp⟩
private theorem zmod_bijective_lem_3 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p 0 x, aux_sym_5456 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨zmod_injective_lem_12 j, by simp [pow_succ']⟩
theorem zmod_lem_154 {i n : ℕ} (h : i < n) : AuxNs234 (aux_sym_1611 p i : ZMod (p ^ n) → _) :=
  (aux_lem_11283 (zmod_bijective_lem_11 n)
    (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem aux_lem_21441 (j : ℕ) : AuxNs234 (aux_sym_5456 p j) :=
  (aux_lem_11283 (zmod_bijective_lem_3 j)
    (aux_lem_30302 (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem zmod_bijective_lem_5 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => aux_sym_1611 p i x :=
  zmod_bijective_lem_11 n
theorem zmod_bijective_lem_7 (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (aux_sym_1611 p 0 x, aux_sym_5456 p j x) :=
  zmod_bijective_lem_3 j
theorem zmod_eq_lem_19 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    aux_sym_5456 p j (x + y) = aux_sym_5456 p j x + aux_sym_5456 p j y + κ (aux_sym_1611 p 0 x) (aux_sym_1611 p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, zmod_eq_lem_50, split, Nat.mul_add_div aux_sym_233]
  simp [aux_sym_5456, eq_of_zmod_lem_27]
theorem zmod_eq_lem_162 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    aux_sym_5456 p j (β * x) = aux_sym_27 p j β * aux_sym_5456 p j x + κ (aux_sym_1611 p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, zmod_eq_lem_50, split, Nat.mul_add_div aux_sym_233, Nat.cast_add, Nat.cast_mul]
  simp only [aux_sym_27, aux_sym_5456, eq_of_zmod_lem_27, pow_zero, Nat.div_one]
theorem aux_sym_2557 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    aux_sym_5456 p j (x + up p j y) = aux_sym_5456 p j x + y ∧ aux_sym_1611 p 0 (x + up p j y) = aux_sym_1611 p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, zmod_eq_lem_50, Nat.add_mul_div_left _ _ aux_sym_233, Nat.cast_add, ZMod.natCast_zmod_val, aux_sym_5456]
  · rw [cast, zmod_eq_lem_244 j.succ_pos]
    simp [aux_sym_1611]
theorem aux_sym_4322 (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (aux_sym_27 p j x) = p * x := by
  rw [up, aux_eq_lem_4768, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem zmod_sum_eq_lem_14 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      aux_sym_1611 p i (∑ α, a α * x α) = ∑ α, aux_sym_1611 p 0 (a α) * aux_sym_1611 p i (x α) + κ fun α => aux_sym_27 p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, zmod_eq_lem_244 hi, split, Nat.mul_add_div (pow_pos aux_sym_233 i), Nat.cast_add, Nat.cast_sum]
  simp only [aux_eq_lem_4768, aux_sym_1611, Nat.cast_mul, pow_zero, Nat.div_one]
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
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n aux_sym_3399 aux_sym_7269
  refine ⟨fun l hl => hN l (aux_sym_3399.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with aux_sym_3679 | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 aux_sym_3679, hk⟩)).trans_lt aux_sym_7269
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def aux_sym_198 (a : ℕ →₀ ZMod q) : aux_sym_1797 → ZMod q := fun ω => a.sum fun l c => c * aux_sym_271 q (ι l) ω
def finsetDef_233 (n : ℕ) : Finset aux_sym_247 := (Finset.range n).image fun l => aux_sym_225 q (ι l)
private theorem of_zmod_lem_260 (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {n : ℕ} (h : AuxNs4788.AuxStruct101 g n) :
    Renaming (AuxNs6756.aux_sym_47 ι hq g.1) (finsetDef_233 q ι n) :=
  AuxNs6756.of_zmod_finset_lem_11 ι hq (AuxNs6756.eq_of_linear_map_zmod_lem_3 ι hq g.1) (fun ω _ => AuxNs6756.eq_of_linear_map_zmod_lem_2 ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem aux_lem_16549 : ∃ ρ : AuxNs4788 (ZMod q) →* auxDef_4947, 2 ≤ q → ∀ g, (∀ a, aux_decl_574 (ρ g) (aux_sym_198 q ι a) = aux_sym_198 q ι (g.1 a)) ∧
    ∀ n, AuxNs4788.AuxStruct101 g n → Renaming (ρ g).1 (finsetDef_233 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((AuxNs6756.aux_sym_47 ι hq).comp (AuxNs4788 (ZMod q)).subtype).codRestrict (aux_sym_4202 aux_sym_247) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => AuxNs6756.eq_of_linear_map_zmod_lem_3 ι hq g.1 ω a, fun n => of_zmod_lem_260 q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
    exact ⟨_, of_zmod_lem_260 q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def aux_sym_7793 : AuxNs4788 (ZMod q) →* auxDef_4947 := (aux_lem_16549 q ι).choose
variable {q}
theorem eq_of_zmod_lem_98 (hq : 2 ≤ q) (g : AuxNs4788 (ZMod q)) (a) : aux_decl_574 (aux_sym_7793 q ι g) (aux_sym_198 q ι a) = aux_sym_198 q ι (g.1 a) :=
  ((aux_lem_16549 q ι).choose_spec hq g).1 a
theorem of_zmod_lem_116 (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {n} (h : AuxNs4788.AuxStruct101 g n) : Renaming (aux_sym_7793 q ι g).1 (finsetDef_233 q ι n) :=
  ((aux_lem_16549 q ι).choose_spec hq g).2 n h
theorem finsupp_eq_lem_8 (l : ℕ) : aux_sym_198 q ι (Finsupp.single l 1) = aux_sym_271 q (ι l) :=
  funext fun ω => AuxNs6756.aux_lem_19409 ι ω l
theorem aux_lem_32335 (a b) : aux_sym_198 q ι (a + b) = fun ω => aux_sym_198 q ι a ω + aux_sym_198 q ι b ω :=
  funext fun ω => (AuxNs6756.ev q ι ω).map_add a b
theorem aux_eq_lem_4425 (c : ZMod q) (a) : aux_sym_198 q ι (c • a) = fun ω => c * aux_sym_198 q ι a ω :=
  funext fun ω => (AuxNs6756.ev q ι ω).map_smul c a
theorem of_zmod_finset_lem_26 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (aux_sym_198 q ι a) (finsetDef_233 q ι n : Set aux_sym_247) :=
  fun _ _ agree => AuxNs6756.aux_eq_lem_8218 ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem aux_lem_7689 (hq : 2 ≤ q) (n : ℕ) : (aux_sym_788.aux_decl_51 (finsetDef_233 q ι n)).Is fun ω (l : Fin n) => aux_sym_271 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (AuxNs6756.aux_iff_lem_1797 hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (AuxNs6756.aux_iff_lem_1797 hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem finsupp_i_union_of_zmod_lem (hq : 2 ≤ q) {g : AuxNs4788 (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (aux_sym_7793 q ι g).1 (s.image (fun l => aux_sym_225 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => aux_sym_225 q (ι l)) := by
  obtain ⟨n, hn⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  rw [← Finset.image_union]
  refine AuxNs6756.of_zmod_finset_lem_11 ι hq (fun ω a => congrFun (eq_of_zmod_lem_98 ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((of_zmod_lem_116 ι hq hn).aux_decl_130.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def zmodDef_53 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (aux_sym_1611 p 0) (by simp [aux_sym_1611])
private theorem eq_of_zmod_lem_361 (a : ℕ →₀ ZMod (p ^ (n + 1))) : zmodDef_53 a = AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) a :=
  Finsupp.ext fun l => eq_of_zmod_lem_220 (a l)
private theorem zmod_lem_77 {x : ZMod (p ^ (n + 1))} (h : aux_sym_1611 p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [aux_sym_1611, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def aux_sym_8070 (p n : ℕ) [Fact p.Prime] : AuxNs6756.AuxNs5263 (aux_sym_9287 p n) where
  sec c := c.val
  fld_1523 := by simp
  aux_sym_511 := by rw [ZMod.val_one, Nat.cast_one]
  fld_2428 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zmod_lem_77 ((eq_of_zmod_lem_220 x).trans h)
theorem zmod_eq_lem_14 : ∃ b : AuxNs4788 (ZMod (p ^ (n + 1))) →* AuxNs4788 (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (zmodDef_53 a) = zmodDef_53 (g.1 a)) ∧ ∀ h m, AuxNs4788.AuxStruct101 h m → ∃ g, b g = h ∧ AuxNs4788.AuxStruct101 g m := by
  let b : AuxNs4788 (ZMod (p ^ (n + 1))) →* AuxNs4788 (ZMod p) :=
    { toFun g := ⟨AuxNs6756.auxDef_4781 (aux_sym_9287 p n) g.1, g.2.mono fun l hl => by
        rw [AuxNs6756.eq_of_linear_map_lem_7, AuxNs6756.aux_eq_lem_6150, LinearEquiv.coe_coe, hl, AuxNs6756.aux_eq_lem_6980, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (AuxNs6756.aux_eq_lem_8765 _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (AuxNs6756.aux_eq_lem_13826 _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, AuxNs4788.AuxStruct101 h m → AuxNs4788.AuxStruct101 g m := fun h => by
    obtain ⟨g, hg, col⟩ := (aux_sym_8070 p n).aux_lem_29120 h.1 _ fun l => (aux_sym_8070 p n).aux_eq_lem_11972 (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, AuxNs6756.AuxNs5263.aux_eq_lem_41]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((aux_sym_8070 p n).aux_subset_lem_86 _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [eq_of_zmod_lem_361, eq_of_zmod_lem_361]
  exact AuxNs6756.aux_eq_lem_3173 _ g.1.toLinearMap a
private theorem zmod_finsupp_eq_of_lin_indep_lem {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodDef_53 (a i)) (i : σ ↪ ℕ) :
    ∃ g : AuxNs4788 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, aux_sym_3399, aux_sym_3679⟩ := AuxNs6756.linear_map_eventually_eq_of_lin_indep_lem _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (aux_sym_8070 p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (aux_sym_8070 p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have aux_sym_6589 : ∀ l, AuxNs6756.aux_sym_2528 (aux_sym_9287 p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [aux_sym_3679, eq_of_zmod_lem_361, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, AuxNs6756.AuxNs5263.aux_eq_lem_11972]
  obtain ⟨g, -, col⟩ := (aux_sym_8070 p n).aux_lem_29120 g₀ v aux_sym_6589
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [aux_sym_3399, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, AuxNs6756.AuxNs5263.aux_eq_lem_41]
private theorem aux_lem_18355 [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : AuxNs4788 (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    AuxNs2909 fun ω α => aux_sym_198 q ι (a α) ω := by
  convert (aux_lem_25377 hq (i.trans ι)).aux_decl_574 (aux_sym_7793 q ι g) using 1
  funext ω α
  rw [← h, ← eq_of_zmod_lem_98 ι hq, finsupp_eq_lem_8]
  rfl
theorem aux_lem_30523 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodDef_53 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : AuxNs4788 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  zmod_finsupp_eq_of_lin_indep_lem a h i
theorem of_lin_indep_zmod_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => zmodDef_53 (a i)) : AuxNs2909 fun ω α => aux_sym_198 _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := zmod_finsupp_eq_of_lin_indep_lem a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact aux_lem_18355 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem of_lin_indep_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : AuxNs2909 fun ω α => aux_sym_198 p ι (a α) ω := by
  obtain ⟨g, aux_sym_3399, hg⟩ := AuxNs6756.linear_map_eventually_eq_of_lin_indep_lem a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact aux_lem_18355 ι (Fact.out : p.Prime).two_le (g := ⟨g, aux_sym_3399⟩) hg
private theorem of_matrix_lem_144 {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem of_matrix_zmod_lem_18 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, aux_sym_1611 p 0 (g l l') = 0) : P g := by
  have h_step_33547 : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ aux_sym_1611 p 0 x = 0 := fun x => by rw [aux_sym_8872, not_not]
  have : IsLocalHom (aux_sym_9287 p n) := ⟨fun x hx => (aux_sym_8872 x).2 ((eq_of_zmod_lem_220 x).trans_ne hx.ne_zero)⟩
  have := (aux_sym_9287 p n).domain_isLocalRing
  refine AuxNs6756.AuxNs3684.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (h_step_33547 _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zmod_lem_77 ((h_step_33547 c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using of_matrix_lem_144 hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := of_matrix_lem_144 (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end AuxNs5246

def aux_sym_4010 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def aux_sym_8286 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem aux_lem_14401 {p q : ℕ} [NeZero q] {E₁ E₂ : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    AuxNs2909 (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) ∧ auxDef_10189 (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) (aux_sym_352 E₁ E₂) ∧
      auxDef_10189 (aux_sym_352 E₁ E₂) (aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      aux_sym_352 (aux_sym_4010 E₁ E₂ s) (aux_sym_8286 E₁ E₂ s) = e ∘ aux_sym_352 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (aux_lem_18682 e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end aux_sym_4249.aux_sym_1256

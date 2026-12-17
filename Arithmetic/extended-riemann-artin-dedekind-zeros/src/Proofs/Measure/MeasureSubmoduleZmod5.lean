module

public import Proofs.Measure.MeasureZmodPrime106
import Proofs.Submodule.SubmoduleZmodPrime5

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

section AuxNs5963

private def aux_sym_225 (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def aux_sym_6838 (p m : ℕ) (s : Finset ℕ) : aux_sym_10453 p m := ⨆ l ∈ s, aux_decl_292 (aux_sym_1256.aux_sym_53 1 l) (m + 3 - l)

private def aux_sym_2748 (p m : ℕ) : aux_sym_10453 p m := aux_sym_6838 p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem of_finset_lem_229 (s : Finset ℕ) : (aux_sym_6838 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem finsupp_le_of_finset_lem (s : Finset ℕ) :
    aux_sym_6838 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem le_of_finset_lem_48 {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : aux_sym_6838 p m s ≤ hyp 1 a :=
  (finsupp_le_of_finset_lem s).trans fun _ aux_sym_6589 => aux_iff_lem_1533.2 ((Finsupp.mem_supported' _ _).1 aux_sym_6589 a h)

omit [Fact p.Prime] in
private theorem eq_of_finset_lem_350 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    aux_sym_6838 p m s = aux_decl_292 (aux_sym_253 a) (m + 3 - a) ⊔ aux_sym_6838 p m (s.erase a) := by
  unfold aux_sym_6838
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem aux_lem_17328 {i : ℕ} (hi : i ≤ m + 1) (a : aux_sym_7019 p m) :
    aux_decl_292 a (m + 3 - (i + 2)) = aux_sym_251 (p ^ i • a) := by
  rw [aux_decl_292, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem finsupp_le_lem_32 (i a b : ℕ) :
    (aux_sym_4184 i a b 0 : aux_sym_10453 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [aux_sym_4184, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem finset_eq_lem_18 {i : ℕ} (hi : i ≤ m) : aux_sym_2748 p m = aux_sym_4184 i (aux_sym_225 m i) (aux_sym_225 m (i + 1)) 0 ⊔
    aux_sym_6838 p m (((Finset.Ico 2 (m + 3)).erase (aux_sym_225 m i)).erase (aux_sym_225 m (i + 1))) := by
  have h0 : aux_sym_225 m i = i + 2 := by unfold aux_sym_225; split <;> omega
  rw [aux_sym_2748, h0, eq_of_finset_lem_350 (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    aux_lem_17328 (i := i) (by omega), aux_sym_4184, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : aux_sym_225 m (i + 1) = i + 3 := by unfold aux_sym_225; split <;> omega
    rw [h1,
      eq_of_finset_lem_350 (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      aux_lem_17328 (i := i + 1) (by omega)]
  · have h1 : aux_sym_225 m (i + 1) = 1 := by unfold aux_sym_225; split <;> omega
    have e1 : (p ^ (i + 1) • aux_sym_253 1 : aux_sym_7019 p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show aux_sym_251 (0 : aux_sym_7019 p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem aux_le_lem_1322 {v : aux_sym_7019 p m} {c : ℕ} (h : v c = 0) : aux_sym_251 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 h)

omit [Fact p.Prime] in
private theorem aux_lem_1302 {v : aux_sym_7019 p m} (aux_sym_6589 : v 0 = 1) {N : aux_sym_10453 p m} (hN : N ≤ hyp 1 0) :
    Disjoint (aux_sym_251 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [aux_sym_6589] using aux_iff_lem_1533.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem aux_eq_lem_9092 {v w : aux_sym_7019 p m} {N : aux_sym_10453 p m} (hw : w ∈ N) :
    aux_sym_251 (v + w) ⊔ N = aux_sym_251 v ⊔ N := by
  have key : ∀ {v w : aux_sym_7019 p m}, w ∈ N → aux_sym_251 (v + w) ⊔ N ≤ aux_sym_251 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end AuxNs5963

namespace AuxNs2134
def aux_sym_4831 (N : aux_sym_10453 p m) (x : AuxNs54 p m ι) : Prop :=
  AuxNs2139 p (fun D i => X.aux_sym_3843 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (aux_sym_251 (aux_sym_253 0)) ⊞₂ X.ζ N
variable {X} {N : aux_sym_10453 p m} {x y : AuxNs54 p m ι}
theorem aux_sym_4831.aux_sym_256 : X.aux_sym_4831 N (0 : AuxNs54 p m ι) :=
  AuxNs2139.aux_lem_439 fun D i => by rw [X.aux_eq_lem_6391]

private theorem aux_sym_4831.shift (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) (y : AuxNs54 p m ι) :
    AuxNs2139 p (fun D i => X.aux_sym_3843 (y + x) D i ⊞₂ X.ζ N) fun D i => X.aux_sym_3843 y D i ⊞₂ X.ζ N := by
  have L : ∀ z, AuxNs2139 p (fun D i => X.aux_sym_5889 y D i • (X.aux_sym_3843 z D i ⊞₂ X.ζ N))
      fun D i => X.aux_sym_3843 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (AuxNs2139.aux_lem_439 fun D i => by rw [AuxNs723.aux_sym_7451, X.aux_eq_lem_16052 y D i h hN]).trans
      ((X.aux_lem_10928 y z).box (AuxNs2139.aux_sym_169 fun _ _ => X.ζ N))
  unfold aux_sym_4831 at hx
  refine (L x).symm.trans ((hx.smul (X.aux_sym_5889 y)).trans ?_)
  simpa only [add_zero, X.aux_eq_lem_6391] using L 0

theorem aux_sym_4831.add (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) (hy : X.aux_sym_4831 N y) :
    X.aux_sym_4831 N (x + y) :=
  (aux_sym_4831.shift h hN hy x).trans hx

theorem aux_sym_4831.aux_sym_191 (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) : X.aux_sym_4831 N (-x) := by
  have S := aux_sym_4831.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (AuxNs2139.aux_lem_439 fun D i => by rw [X.aux_eq_lem_6391])

variable (X)

private theorem aux_lem_2929 : X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 (1 : aux_sym_3974 (ι → aux_sym_7932 p)) (aux_sym_253 (aux_sym_225 m 0))) := by
  have h0 : aux_sym_225 m 0 = 2 := by unfold aux_sym_225; split <;> omega
  have e : aux_sym_10448 (1 : aux_sym_3974 (ι → aux_sym_7932 p)) (aux_sym_253 (aux_sym_225 m 0) : aux_sym_7019 p m) = Finsupp.single 1 (aux_sym_253 2) := by
    simpa [h0, aux_lem_26791] using finsupp_eq_lem_105 (p := p) (m := m) (1 : ℤ) (1 : ι → aux_sym_7932 p) (aux_sym_253 2)
  have mem : (aux_sym_253 2 : aux_sym_7019 p m) ∈ aux_sym_2748 p m := by
    rw [aux_sym_2748, eq_of_finset_lem_350 (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), aux_lem_17328 (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : aux_sym_7019 p m) (aux_sym_6589 : v 0 = 1) : X.ζ (aux_sym_251 v ⊔ aux_sym_2748 p m) = X.ζ (aux_sym_251 v) ⊞₂ X.ζ (aux_sym_2748 p m) :=
    X.aux_eq_lem_8038 (.inl (Submodule.fg_span_singleton _)) (.inl (of_finset_lem_229 _))
      (aux_lem_1302 aux_sym_6589 (le_of_finset_lem_48 (by simp)))
  unfold aux_sym_4831
  rw [e]
  refine ((X.finsupp_lem_59 (aux_sym_253 2)).box (AuxNs2139.aux_sym_169 fun _ _ => X.ζ (aux_sym_2748 p m))).trans (AuxNs2139.aux_lem_439 fun D i => ?_)
  show X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 2 : aux_sym_7019 p m).erase 0)) ⊞₂ X.ζ (aux_sym_2748 p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), aux_eq_lem_9092 mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → aux_sym_7932 p)

variable (a b) in
private def aux_sym_7843 (D : ℕ) (x : ι) : AuxNs723 (Ω.Sub Unit) :=
  (X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹ * X.aux_sym_9676 a (aux_sym_253 b) D (s x + t x) * (X.aux_sym_9676 a (aux_sym_253 b) D (s x))⁻¹

private theorem aux_eq_lem_6283 (D : ℕ) (x : ι) (h : AuxNs3625 N) (hN : N ≤ hyp 1 a) :
    X.aux_sym_7843 a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.aux_eq_lem_10232 a (aux_sym_253 b) D r h hN
  rw [aux_sym_7843, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem aux_lem_1516 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) :
    AuxNs2139 p (fun D x => X.aux_sym_7843 a b s t D x • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a)) D x)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + -aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b))) := by
  have h0 : ∀ u, (0 : AuxNs54 p m ι) u a = 0 := fun _ => rfl
  have h1 := aux_eq_zero_lem_321 hab (-(aux_sym_1028 s * χ)) h0
  have h2 := aux_eq_zero_lem_321 hab (aux_sym_1028 (s + t) * χ) h1
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans
    ((((X.aux_lem_25605 ha χ h0 hb hab s).smul fun D x => X.aux_sym_9676 a (aux_sym_253 b) D (s x + t x)).smul
      fun D x => (X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹).trans
    (((X.aux_lem_9817 ha χ h1 hb hab (s + t)).smul fun D x => (X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹).trans
      ((X.aux_lem_25605 ha χ h2 hb hab t).trans (AuxNs2139.aux_lem_439 fun D x => congrArg (X.aux_sym_3843 · D x)
        (by rw [add_zero, ← aux_lem_6893, ← aux_lem_6893, ← aux_eq_lem_9727, aux_sym_180]; congr 2; ring)))))
  rw [aux_sym_7843, mul_smul, mul_smul, add_zero]

private theorem aux_lem_13576 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : AuxNs3625 N)
    (hN : N ≤ hyp 1 0)
    (rel : AuxNs2139 p (fun D x => X.aux_sym_7843 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : aux_sym_3974 (ι → aux_sym_7932 p)}
    (hχ : X.aux_sym_4831 N (aux_sym_10448 χ (aux_sym_253 a))) : X.aux_sym_4831 N (aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b)) := by
  have H : X.aux_sym_4831 N (aux_sym_10448 χ (aux_sym_253 a) + -aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b)) := by
    have hz : (aux_sym_251 (aux_sym_253 0) : aux_sym_10453 p m) ≤ hyp 1 a :=
      aux_le_lem_1322 (Finsupp.single_eq_of_ne ha)
    unfold aux_sym_4831 at hχ ⊢
    refine ((X.aux_lem_1516 s t ha hb hab χ).box rel).symm.trans ?_
    refine (AuxNs2139.aux_lem_439 fun D x => (AuxNs723.aux_sym_7451 _ _ _).symm).trans
      ((hχ.smul (X.aux_sym_7843 a b s t)).trans ?_)
    refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans ((AuxNs2139.aux_sym_169 fun _ _ => X.ζ (aux_sym_251 (aux_sym_253 0))).box rel)
    rw [AuxNs723.aux_sym_7451, X.aux_eq_lem_6283 s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (aux_sym_4831.aux_sym_191 h hN H).add h hN hχ

private theorem aux_lem_17767 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    AuxNs2139 p (fun D x => X.aux_sym_7843 (aux_sym_225 m i) (aux_sym_225 m (i + 1)) s t D x • X.ζ (aux_sym_2748 p m))
      fun _ _ => X.ζ (aux_sym_2748 p m) := by
  have hab : aux_sym_225 m i ≠ aux_sym_225 m (i + 1) := by unfold aux_sym_225; split <;> split <;> omega
  have aux_sym_1346 : AuxNs3625 (aux_sym_4184 i (aux_sym_225 m i) (aux_sym_225 m (i + 1)) 0 : aux_sym_10453 p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [finset_eq_lem_18 hi, X.aux_eq_lem_8038 aux_sym_1346 (.inl (of_finset_lem_229 _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (finsupp_le_lem_32 _ _ _)
      (finsupp_le_of_finset_lem _))]
  exact (AuxNs2139.aux_lem_439 fun D x => AuxNs723.aux_sym_7451 _ _ _).trans ((X.aux_lem_6154 hi hab s t hst).box
    (AuxNs2139.aux_lem_439 fun D x => X.aux_eq_lem_6283 s t D x (.inl (of_finset_lem_229 _)) (le_of_finset_lem_48 (by simp))))

end Step

private theorem finset_prod_mem_lem_3 (s t : ℕ → ι → aux_sym_7932 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 (∏ j ∈ Finset.range i, aux_sym_180 (s j) (t j)) (aux_sym_253 (aux_sym_225 m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.aux_lem_2929
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.aux_lem_13576 (s i) (t i) (by unfold aux_sym_225; split <;> omega) (by unfold aux_sym_225; split <;> omega)
      (by unfold aux_sym_225; split <;> split <;> omega) (.inl (of_finset_lem_229 _)) (le_of_finset_lem_48 (by simp))
      (X.aux_lem_17767 (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem aux_lem_9528 {χ : aux_sym_3974 (ι → aux_sym_7932 p)} (h : X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 χ (aux_sym_253 1))) :
    X.aux_sym_4831 ⊥ (aux_sym_10448 χ (aux_sym_253 1)) := by
  obtain ⟨c, hc⟩ := h
  refine AuxNs2139.box ⟨c, hc.mono fun D hD i => X.of_finset_i_sup_lem 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (AuxNs2139.aux_sym_169 _)
  all_goals
    have aux_sym_7560 : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have h_step_17229 : l ≠ 0 := by omega
  · refine X.aux_lem_12785 (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      aux_le_lem_1322 ?_⟩)
      (.inr ⟨aux_lem_33376 1 0, aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne h_step_17229.symm)⟩)
      (fun t => by
        rw [coeff_eq_lem_30]
        exact zsmul_mem (aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne h_step_17229, Finsupp.single_eq_of_ne h_step_17229] using aux_iff_lem_1533.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      aux_le_lem_1322 (Finsupp.single_eq_of_ne h_step_17229)⟩)

theorem prod_lem_10 (s t : Fin (m + 1) → ι → aux_sym_7932 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.aux_sym_4831 ⊥ (aux_sym_10448 (∏ j, aux_sym_180 (s j) (t j)) (aux_sym_253 1)) := by
  have e :=
    X.finset_prod_mem_lem_3 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show aux_sym_225 m (m + 1) = 1 by unfold aux_sym_225; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.aux_lem_9528 e

theorem aux_lem_12846 {χ χ' : aux_sym_3974 (ι → aux_sym_7932 p)} (h : χ - χ' ∈ aux_sym_407 (ι → aux_sym_7932 p) ^ (m + 1)) :
    AuxNs2139 p (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 1))) (X.aux_sym_3843 (aux_sym_10448 χ' (aux_sym_253 1))) := by
  have A : AuxNs3625 (⊥ : aux_sym_10453 p m) := .inl Submodule.fg_bot
  have B : (⊥ : aux_sym_10453 p m) ≤ hyp 1 0 := bot_le
  have F : X.aux_sym_4831 ⊥ (aux_sym_10448 (χ - χ') (aux_sym_253 1)) := by
    have hc := prod_ne_zero_lem_14 m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.prod_lem_10 s t hst
    | zero => rw [aux_lem_18898]; exact aux_sym_4831.aux_sym_256
    | add x y _ _ hx hy => rw [aux_lem_6893]; exact hx.add A B hy
    | neg x _ hx => rw [aux_eq_lem_9727]; exact hx.aux_sym_191 A B
  have S := aux_sym_4831.shift A B F (aux_sym_10448 χ' (aux_sym_253 1))
  rw [← aux_lem_6893, add_sub_cancel] at S
  simpa only [X.aux_sym_8186.bot, aux_sym_4274] using S
end AuxNs2134

end aux_sym_4249.AuxNs4096

module

public import Proofs.Measure.MeasureZmodPrime30
import Proofs.Submodule.SubmoduleLinearMapZmod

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
private theorem zmod_finsupp_mem_lem {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (aux_sym_253 l : aux_sym_7019 p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem finsupp_le_of_finset_lem (s : Finset ℕ) : aux_sym_6838 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_finsupp_mem_lem (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem le_of_finset_lem_48 {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : aux_sym_6838 p m s ≤ hyp 1 a := fun _ aux_sym_6589 =>
  aux_iff_lem_1533.2 ((Finsupp.mem_supported' _ _).1 (finsupp_le_of_finset_lem s aux_sym_6589) a h)

omit [Fact p.Prime] in
private theorem aux_le_lem_6055 : aux_sym_2748 p m ≤ hyp 1 0 := le_of_finset_lem_48 (by simp)

omit [Fact p.Prime] in
private theorem eq_of_finset_lem_350 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    aux_sym_6838 p m s = aux_decl_292 (aux_sym_253 a) (m + 3 - a) ⊔ aux_sym_6838 p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem aux_lem_17328 {i : ℕ} (hi : i ≤ m + 1) (a : aux_sym_7019 p m) : aux_decl_292 a (m + 3 - (i + 2)) = aux_sym_251 (p ^ i • a) := by
  rw [aux_decl_292, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem aux_eq_lem_12554 (i a b : ℕ) : (aux_sym_4184 i a b 0 : aux_sym_10453 p m) = aux_sym_251 (p ^ i • aux_sym_253 a) ⊔ aux_sym_251 (p ^ (i + 1) • aux_sym_253 b) := by
  rw [aux_sym_4184, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem finsupp_le_lem_32 (i a b : ℕ) : (aux_sym_4184 i a b 0 : aux_sym_10453 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [aux_eq_lem_12554, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_finsupp_mem_lem (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_finsupp_mem_lem (by simp) _))

omit [Fact p.Prime] in
private theorem finset_eq_lem_18 {i : ℕ} (hi : i ≤ m) : aux_sym_2748 p m = aux_sym_4184 i (aux_sym_225 m i) (aux_sym_225 m (i + 1)) 0 ⊔
    aux_sym_6838 p m (((Finset.Ico 2 (m + 3)).erase (aux_sym_225 m i)).erase (aux_sym_225 m (i + 1))) := by
  rw [aux_sym_2748, eq_of_finset_lem_350 (a := i + 2) (by simp; omega), aux_lem_17328 (by omega), aux_eq_lem_12554, aux_sym_225, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [aux_sym_225, ite_eq_left (by omega), eq_of_finset_lem_350 (a := i + 1 + 2) (by simp; omega), aux_lem_17328 (by omega)]
  · rw [aux_sym_225, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, aux_sym_251, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem aux_lem_1302 {v : aux_sym_7019 p m} (aux_sym_6589 : v 0 = 1) {N : aux_sym_10453 p m} (hN : N ≤ hyp 1 0) : Disjoint (aux_sym_251 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [aux_sym_6589] using aux_iff_lem_1533.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem aux_eq_lem_9092 {v w : aux_sym_7019 p m} {N : aux_sym_10453 p m} (hw : w ∈ N) : aux_sym_251 (v + w) ⊔ N = aux_sym_251 v ⊔ N := by
  have key : ∀ {v w : aux_sym_7019 p m}, w ∈ N → aux_sym_251 (v + w) ⊔ N ≤ aux_sym_251 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem aux_eq_zero_lem_1746 {a b : ℕ} (h : a ≠ b) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) (t : ι → aux_sym_7932 p) :
    aux_sym_10448 χ (aux_sym_253 b : aux_sym_7019 p m) t a = 0 := by
  simp [aux_sym_10448, Finsupp.single_eq_of_ne h]

end AuxNs5963

namespace AuxNs2134
def aux_sym_4831 (N : aux_sym_10453 p m) (x : AuxNs54 p m ι) : Prop :=
  AuxNs2139 p (fun D i => X.aux_sym_3843 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (aux_sym_251 (aux_sym_253 0)) ⊞₂ X.ζ N
variable {X} {N : aux_sym_10453 p m} {x y : AuxNs54 p m ι}
theorem aux_sym_4831.aux_sym_256 : X.aux_sym_4831 N (0 : AuxNs54 p m ι) := AuxNs2139.aux_lem_439 fun D i => by rw [aux_eq_lem_6391]

private theorem aux_sym_4831.shift (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) (y : AuxNs54 p m ι) :
    AuxNs2139 p (fun D i => X.aux_sym_3843 (y + x) D i ⊞₂ X.ζ N) fun D i => X.aux_sym_3843 y D i ⊞₂ X.ζ N := by
  have e : ∀ z : AuxNs54 p m ι, AuxNs2139 p (fun D i => X.aux_sym_5889 y D i • (X.aux_sym_3843 z D i ⊞₂ X.ζ N))
      fun D i => X.aux_sym_3843 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (AuxNs2139.aux_lem_439 fun D i => by rw [AuxNs723.aux_sym_7451, X.aux_eq_lem_16052 y D i h hN]).trans ((X.aux_lem_10928 y z).box (.aux_sym_169 _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((AuxNs2139.smul _ (AuxNs2139.trans hx aux_sym_4831.aux_sym_256.symm)).trans e₀)

theorem aux_sym_4831.add (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) (hy : X.aux_sym_4831 N y) : X.aux_sym_4831 N (x + y) :=
  (hy.shift h hN x).trans hx

theorem aux_sym_4831.aux_sym_191 (h : AuxNs3625 N) (hN : N ≤ hyp 1 0) (hx : X.aux_sym_4831 N x) : X.aux_sym_4831 N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans aux_sym_4831.aux_sym_256

variable (X)

private theorem aux_lem_2929 : X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 (1 : aux_sym_3974 (ι → aux_sym_7932 p)) (aux_sym_253 (aux_sym_225 m 0))) := by
  have one : aux_sym_10448 (1 : aux_sym_3974 (ι → aux_sym_7932 p)) (aux_sym_253 (aux_sym_225 m 0) : aux_sym_7019 p m) = Finsupp.single 1 (aux_sym_253 2) := by
    simpa [aux_sym_1028, aux_sym_225, MonoidAlgebra.one_def] using finsupp_eq_lem_105 (p := p) (m := m) (ι := ι) 1 1 (aux_sym_253 2)
  have mem : (aux_sym_253 2 : aux_sym_7019 p m) ∈ aux_sym_2748 p m := by
    rw [aux_sym_2748, eq_of_finset_lem_350 (a := 0 + 2) (by simp), aux_lem_17328 (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : aux_sym_7019 p m, v 0 = 1 → X.ζ (aux_sym_251 v) ⊞₂ X.ζ (aux_sym_2748 p m) = X.ζ (aux_sym_251 v ⊔ aux_sym_2748 p m) := fun _ aux_sym_6589 =>
    (X.aux_eq_lem_8038 (.inl (Submodule.fg_span_singleton _)) (.inl (of_finset_lem_229 _)) (aux_lem_1302 aux_sym_6589 aux_le_lem_6055)).symm
  rw [aux_sym_4831, one]
  refine ((X.finsupp_lem_59 _).box (.aux_sym_169 _)).trans (.aux_lem_439 fun _ _ => ?_)
  change X.ζ (aux_sym_251 (aux_sym_253 0 + (aux_sym_253 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), aux_eq_lem_9092 mem]

section Step
variable {a b : ℕ} (s t : ι → aux_sym_7932 p)

variable (a b) in
private def aux_sym_7843 (D : ℕ) (x : ι) : AuxNs723 (Ω.Sub Unit) :=
  (X.aux_sym_9676 a (aux_sym_253 b) D (t x))⁻¹ * X.aux_sym_9676 a (aux_sym_253 b) D (s x + t x) * (X.aux_sym_9676 a (aux_sym_253 b) D (s x))⁻¹

private theorem aux_eq_lem_6283 (D : ℕ) (x : ι) (h : AuxNs3625 N) (hN : N ≤ hyp 1 a) : X.aux_sym_7843 a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.aux_sym_9676 a (aux_sym_253 b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.aux_eq_lem_10232 _ _ _ _ h hN).symm
  rw [aux_sym_7843, mul_smul, mul_smul, inv, X.aux_eq_lem_10232 _ _ _ _ h hN, inv]

private theorem aux_lem_1516 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) :
    AuxNs2139 p (fun D x => X.aux_sym_7843 a b s t D x • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a)) D x)
      (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 a) + -aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b))) := by
  have off : ∀ (χ' : aux_sym_3974 (ι → aux_sym_7932 p)) {y : AuxNs54 p m ι}, (∀ r, y r a = 0) → ∀ r, (aux_sym_10448 χ' (aux_sym_253 b) + y : AuxNs54 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, aux_eq_zero_lem_1746 hab, hy, add_zero]
  have h₀ : ∀ r, (0 : AuxNs54 p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.aux_lem_25605 ha χ h₀ hb hab s
  have h₂ := X.aux_lem_9817 ha χ (off (-(aux_sym_1028 s * χ)) h₀) hb hab (s + t)
  have h₃ := X.aux_lem_25605 ha χ (off (aux_sym_1028 (s + t) * χ) (off (-(aux_sym_1028 s * χ)) h₀)) hb hab t
  have e : aux_sym_10448 (-(aux_sym_1028 t * χ)) (aux_sym_253 b) + (aux_sym_10448 (aux_sym_1028 (s + t) * χ) (aux_sym_253 b) + (aux_sym_10448 (-(aux_sym_1028 s * χ)) (aux_sym_253 b) + 0)) =
      -aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b : aux_sym_7019 p m) := by
    rw [add_zero, ← aux_lem_6893, ← aux_lem_6893, ← aux_eq_lem_9727, aux_sym_180]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (aux_sym_10448 χ (aux_sym_253 a))] at h₁
  exact (AuxNs2139.aux_lem_439 fun D x => by rw [aux_sym_7843, mul_smul, mul_smul]; rfl).trans
    ((AuxNs2139.smul _ ((AuxNs2139.smul _ h₁).trans h₂)).trans h₃)

private theorem aux_lem_13576 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : AuxNs3625 N) (hN : N ≤ hyp 1 0)
    (rel : AuxNs2139 p (fun D x => X.aux_sym_7843 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : aux_sym_3974 (ι → aux_sym_7932 p)}
    (hχ : X.aux_sym_4831 N (aux_sym_10448 χ (aux_sym_253 a))) : X.aux_sym_4831 N (aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b)) := by
  have aux_sym_5944 : aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne ha))
  have aux_sym_864 : X.aux_sym_4831 N (aux_sym_10448 χ (aux_sym_253 a) + -aux_sym_10448 (χ * aux_sym_180 s t) (aux_sym_253 b)) := by
    refine ((X.aux_lem_1516 s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (AuxNs2139.aux_lem_439 fun D x => (AuxNs723.aux_sym_7451 _ _ _).symm).trans ((AuxNs2139.smul _ hχ).trans ?_)
    refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans ((AuxNs2139.aux_sym_169 _).box rel)
    rw [AuxNs723.aux_sym_7451, X.aux_eq_lem_6283 s t D x (.inl (Submodule.fg_span_singleton _)) aux_sym_5944]
  simpa using hχ.add h hN (aux_sym_864.aux_sym_191 h hN)

private theorem aux_lem_17767 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    AuxNs2139 p (fun D x => X.aux_sym_7843 (aux_sym_225 m i) (aux_sym_225 m (i + 1)) s t D x • X.ζ (aux_sym_2748 p m)) fun _ _ => X.ζ (aux_sym_2748 p m) := by
  have ne : aux_sym_225 m i ≠ aux_sym_225 m (i + 1) := by unfold aux_sym_225; split_ifs <;> omega
  have fg : (aux_sym_4184 i (aux_sym_225 m i) (aux_sym_225 m (i + 1)) 0 : aux_sym_10453 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [finset_eq_lem_18 hi, X.aux_eq_lem_8038 (.inl fg) (.inl (of_finset_lem_229 _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (finsupp_le_lem_32 _ _ _) (finsupp_le_of_finset_lem _))]
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans ((X.aux_lem_6154 hi ne s t hst).box (.aux_sym_169 _))
  rw [AuxNs723.aux_sym_7451, X.aux_eq_lem_6283 s t D x (.inl (of_finset_lem_229 _)) (le_of_finset_lem_48 (by simp)), aux_sym_7843]

end Step

private theorem finset_prod_mem_lem_3 (s t : ℕ → ι → aux_sym_7932 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 (∏ j ∈ Finset.range i, aux_sym_180 (s j) (t j)) (aux_sym_253 (aux_sym_225 m i))) := by
  induction i with
  | zero => exact X.aux_lem_2929
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.aux_lem_13576 _ _ ?_ ?_ ?_ (.inl (of_finset_lem_229 _)) aux_le_lem_6055 (X.aux_lem_17767 _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold aux_sym_225; split_ifs <;> omega

private theorem aux_lem_9528 {χ : aux_sym_3974 (ι → aux_sym_7932 p)} (h : X.aux_sym_4831 (aux_sym_2748 p m) (aux_sym_10448 χ (aux_sym_253 1))) : X.aux_sym_4831 ⊥ (aux_sym_10448 χ (aux_sym_253 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : aux_sym_2902 p m) l, AuxNs6004 1 l (aux_sym_251 (aux_sym_253 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, aux_iff_lem_1533.1 hu]))⟩
  refine AuxNs2139.box ?_ (.aux_sym_169 _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => of_finset_i_sup_lem 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.aux_lem_12785 (line l (by omega)) (.inr ⟨aux_lem_33376 1 0, aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => aux_iff_lem_1533.2 (aux_eq_zero_lem_1746 (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem prod_lem_10 (s t : Fin (m + 1) → ι → aux_sym_7932 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.aux_sym_4831 ⊥ (aux_sym_10448 (∏ j, aux_sym_180 (s j) (t j)) (aux_sym_253 1)) := by
  have e := X.finset_prod_mem_lem_3 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, aux_sym_225, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.aux_lem_9528 e

theorem aux_lem_12846 {χ χ' : aux_sym_3974 (ι → aux_sym_7932 p)} (h : χ - χ' ∈ aux_sym_407 (ι → aux_sym_7932 p) ^ (m + 1)) :
    AuxNs2139 p (X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 1))) (X.aux_sym_3843 (aux_sym_10448 χ' (aux_sym_253 1))) := by
  have adm : AuxNs3625 (⊥ : aux_sym_10453 p m) := .inl Submodule.fg_bot
  have fx : X.aux_sym_4831 ⊥ (aux_sym_10448 (χ - χ') (aux_sym_253 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.aux_sym_4831 ⊥ (aux_sym_10448 ψ (aux_sym_253 1))) ?_ ?_ ?_ ?_ (prod_ne_zero_lem_14 m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.prod_lem_10 s t hst
    · rw [aux_lem_18898]; exact aux_sym_4831.aux_sym_256
    · intro ψ ψ' _ _ hψ hψ'
      rw [aux_lem_6893]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [aux_eq_lem_9727]; exact hψ.aux_sym_191 adm bot_le
  have e := fx.shift adm bot_le (aux_sym_10448 χ' (aux_sym_253 1))
  rw [← aux_lem_6893, add_sub_cancel, X.aux_sym_8186.bot] at e
  simpa only [aux_sym_4274] using e
end AuxNs2134

end aux_sym_4249.AuxNs4096

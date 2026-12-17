module

public import Proofs.Measure.MeasureFinrankSubmodule9

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6015
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6015 (aux_eq_lem_4487)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6015
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5986 (AuxNs4094 Tag matrixDef_274 eq_of_matrix_lem_408 aux_lem_23404 aux_lem_10369)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5986 (iff_of_zmod_lem_7 auxDef_7151)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986.Tag
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5986.Tag (move)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986.Tag
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_928 aux_lem_23404 i_sup_lem_12)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs5986

open aux_sym_10020 AuxNs355 aux_sym_3844 Submodule

section h_step_6295

variable {K : Type} [Field K] {N : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem of_matrix_lem_63 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : auxDef_7151 t (fun i => if c i then x i else y i) α =
      auxDef_7151 (fun k i => if c i then t k i else 0) x α ⊔
        auxDef_7151 (fun k i => if c i then 0 else t k i) y α := by
  simp only [auxDef_7151, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [AuxStruct26.Sub.aux_sym_139] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      AuxStruct26.Sub.matrix_eq_lem_244] <;> simp

theorem of_matrix_lem_377 (ψ : N.toAuxStruct26.Hom N.toAuxStruct26)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), aux_sym_6360 (M := N) (ψ.app ι S) = aux_sym_6360 S) {a b : N.F}
    (o : aux_sym_6440.aux_sym_9799 a b) (ha : aux_decl_926 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, aux_decl_926 ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, aux_decl_926 ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, aux_sym_6440.AuxNs5301 a b (x i) ∧ aux_sym_6440.AuxNs5301 a b (y i))
    (k' : ∀ i, aux_sym_6440.AuxNs5301 a b (x' i) ∧ aux_sym_6440.AuxNs5301 a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : aux_sym_6360 (auxDef_7151 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      aux_sym_6360 (auxDef_7151 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : aux_sym_6440.aux_sym_9799 a (aux_decl_926 ψ (hψ Unit) b) := ha ▸ aux_sym_3844.aux_lem_8935 ψ _ o
  have aux_sym_4128 := fun i => aux_sym_3844.aux_lem_13510 ψ (hψ Unit) o (k i).1
  have aux_sym_10871 := fun i => aux_sym_3844.aux_lem_13510 ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at aux_sym_4128 aux_sym_10871
  rw [← hψ κ (auxDef_7151 t (fun i => if c i then x i else y i ⊞₂ b) α), eq_of_matrix_lem_408 ψ (hψ Unit)]
  have e : (fun i => aux_decl_926 ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ aux_decl_926 ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [aux_sym_3844.aux_sym_1736, hx, hy]
  rw [e, of_matrix_lem_63, of_matrix_lem_63]
  exact i_sup_lem_12 o o' x' y' (fun i => ⟨(k' i).1, aux_sym_4128 i⟩) (fun i => ⟨(k' i).2, aux_sym_10871 i⟩) _ _ α α

end h_step_6295

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

theorem aux_lem_6645 {R : Type} [CommRing R] {g : AuxNs4788 R} {d d' : ℕ} (h : AuxNs4788.AuxStruct101 g d) (hd : d ≤ d') :
    AuxNs4788.AuxStruct101 g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem le_of_zmod_lem_20 {g : AuxNs4788 (ZMod p)} {d : ℕ} (h : AuxNs4788.AuxStruct101 g d) :
    (aux_sym_7833 p d).map g.1.toLinearMap ≤ aux_sym_7833 p d := by
  conv_lhs => rw [aux_sym_7833, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact finset_iff_lem_3.2 (h.2 i (by simpa using hi))

theorem eq_of_zmod_lem_41 {g : AuxNs4788 (ZMod p)} {d : ℕ} (h : AuxNs4788.AuxStruct101 g d) (h' : AuxNs4788.AuxStruct101 g⁻¹ d) :
    (aux_sym_7833 p d).map g.1.toLinearMap = aux_sym_7833 p d := by
  exact le_antisymm (le_of_zmod_lem_20 h) fun v aux_sym_6589 =>
    ⟨(g⁻¹).1 v, le_of_zmod_lem_20 h' ⟨v, aux_sym_6589, rfl⟩, g.1.apply_symm_apply v⟩

theorem aux_lem_20234 (d d' : auxDef_270 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem zmod_eq_lem_73 {u v : auxDef_270 p} {φ : AuxNs781 p} (hu : φ u ≠ 0) (aux_sym_6589 : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, aux_sym_6589, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.aux_sym_60 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (auxDef_270 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ aux_sym_7833 p d₀

def Tag.AuxNs1162 (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ aux_sym_7833 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.eventually_filter_lem_16 : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.AuxNs1162 d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact eventually_filter_mem_lem_13 d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.AuxNs1162.aux_lem_490 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.AuxNs1162 d₀ → τ.aux_sym_60 d₀ ≤ aux_sym_7833 p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.aux_eq_lem_742 {d₀ : ℕ} {g : AuxNs6406 p} (hg : (aux_sym_7833 p d₀).map g.1.toLinearMap = aux_sym_7833 p d₀) :
    ∀ τ : Tag p, (τ.move g).aux_sym_60 d₀ = (τ.aux_sym_60 d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.aux_sym_60, Submodule.map_span]
  · rw [Tag.move, Tag.aux_sym_60, Tag.aux_sym_60, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : aux_sym_6687 W j} (T : AuxNs6015 (auxDef_8671 W j) (aux_sym_1152 G)) [W.IsDense] {D : AuxNs413 W} {η l : ℝ}
  (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)

include h hG

theorem aux_eq_lem_9723 {d₀ : ℕ} {g : aux_sym_2902 p j} (hg : AuxNs4788.AuxStruct101 g d₀) {g' : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p}
    (lift : ∀ a, g' (zmodDef_53 a) = zmodDef_53 (g.1 a)) {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)}
    (hB : AuxStruct50 ≤ aux_sym_7833 p d₀) (hB' : h_step_46006 ≤ aux_sym_7833 p d₀) (e : h_step_46006 = AuxStruct50.map g'.toLinearMap) :
    T.b.aux_sym_4638 g (aux_sym_10856 T AuxStruct50) = aux_sym_10856 T h_step_46006 ∧ T.b.aux_sym_4638 g (aux_sym_9587 T d₀ AuxStruct50) = aux_sym_9587 T d₀ h_step_46006 := by
  have hρ : ∀ d, d₀ ≤ d → (auxDef_8671 W j).aux_sym_4638 g (aux_sym_3952 G AuxStruct50 d) = aux_sym_3952 G h_step_46006 d := fun d hd => by
    rw [aux_eq_lem_8247]
    exact aux_eq_lem_1223 h hG (hB.trans (aux_le_lem_2622 hd)) (aux_lem_6645 hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [aux_sym_9587, aux_sym_9587, AuxNs6015.aux_eq_lem_4487, hρ d₀ le_rfl]⟩
  rw [aux_sym_10856, aux_sym_10856, T.fld_396 g _ (aux_lem_10667 h hG hB)]
  exact T.eq_of_eventually_filter_lem_7 ((aux_lem_10667 h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem aux_lem_22775 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.AuxNs1162 d₀ →
    Sum.elim (fun d => aux_sym_10856 T (span (ZMod p) {d})) (fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ.1)) τ =
      if τ.isLeft then aux_sym_10856 T (τ.aux_sym_60 d₀) else aux_sym_9587 T d₀ (τ.aux_sym_60 d₀) ⊞₂ auxDef_3204 T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact linear_map_eq_of_finsupp_lem T h hG φ.2 hb

theorem aux_sym_2250 :
    matrixDef_274 (Sum.elim (fun d => aux_sym_10856 T (span (ZMod p) {d})) fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.eventually_filter_lem_16 (a i)).and
    ((eventually_all.2 fun i => Tag.eventually_filter_lem_16 (Tag.move g (a i))).and
    ((AuxNs4788.eventually_filter_lem_39 (⟨g.1, g.2⟩ : AuxNs4788 (ZMod p))).and
      (AuxNs4788.eventually_filter_lem_39 (⟨g.1, g.2⟩ : AuxNs4788 (ZMod p))⁻¹)))).exists
  have aux_sym_1012 := eq_of_zmod_lem_41 hi hi'
  obtain ⟨b, -, hb, hl⟩ := zmod_eq_lem_14 (p := p) (n := j)
  obtain ⟨G', hG', aux_sym_7472⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (zmodDef_53 a) = zmodDef_53 (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.AuxNs1162.aux_lem_490 (ha i)
  have s' := fun i => Tag.AuxNs1162.aux_lem_490 (ha' i)
  have mv := fun i => aux_eq_lem_9723 T h hG aux_sym_7472 lift (s i) (s' i) (Tag.aux_eq_lem_742 aux_sym_1012 (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => aux_lem_22775 T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => aux_lem_22775 T h hG (ha i), pe']
  exact of_matrix_lem_377 (T.b.hom G') (T.b.aux_sym_6360 G') (aux_lem_21717 T h hG d₀)
    (aux_eq_lem_9723 T h hG aux_sym_7472 lift le_rfl le_rfl aux_sym_1012.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨aux_lem_27103 T h hG (s i), aux_lem_5739 T h hG (s i)⟩)
    (fun i => ⟨aux_lem_27103 T h hG (s' i), aux_lem_5739 T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem aux_lem_30319 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    aux_sym_6440.aux_sym_9799 (aux_sym_10856 T (span (ZMod p) {d})) (T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((eventually_filter_mem_lem_13 d).and (Tag.eventually_filter_lem_16 (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [linear_map_eq_of_finsupp_lem T h hG hφ hb]
  refine aux_lem_25967 T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (linear_map_eq_of_submodule_zmod_lem hB (mem_span_singleton_self d) hd)
  rintro v ⟨aux_sym_6589, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 aux_sym_6589
  simp_all [LinearMap.mem_ker]

theorem zmod_lem_143 :
    AuxNs4094 (fun d => aux_sym_10856 T (span (ZMod p) {d})) fun φ => T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → finsuppDef_53 p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (aux_sym_928 k i).trans (if_neg (by omega))
  have H0 := linear_map_eq_of_finsupp_lem T h hG (aux_lem_23404 0) (hb 0 z)
  have H1 := linear_map_eq_of_finsupp_lem T h hG (aux_lem_23404 1) (hb 1 w)
  have h_step_40709 := linear_map_eq_of_finsupp_lem T h hG aux_lem_10369 (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ aux_sym_7833 p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (aux_mem_lem_593 hi)
  have aux_sym_2718 : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (finsuppDef_53 p i) ⊓ aux_sym_7833 p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, aux_sym_928, hik], aux_mem_lem_593 hk⟩
  have aux_sym_9204 := linear_map_eq_of_submodule_zmod_lem inf_le_right (aux_sym_2718 0 1 zero_ne_one w) (φ := finsuppDef_53 p 1) (by simp [aux_sym_928])
  have aux_sym_2866 := zmod_eq_lem_73 (φ := finsuppDef_53 p 0) (u := e p 0) (v := e p 1) (by simp [aux_sym_928])
    (by simp [aux_sym_928])
  have aux_sym_5926 := aux_eq_zero_lem_2145 T h hG (m 0 z) (m 1 w) aux_sym_2866
  refine ⟨?_, aux_sym_2250 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, aux_eq_zero_lem_207 T h hG (m 0 z),
    aux_lem_30319 T h hG (aux_lem_23404 0) (by simp [aux_sym_928]), aux_sym_5926, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, aux_eq_zero_lem_1123 T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.eventually_filter_lem_16 (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [linear_map_eq_of_finsupp_lem T h hG ((iff_of_zmod_lem_7 hc).2 hφ) (fun i hi => by simp [hd i hi]), linear_map_eq_of_finsupp_lem T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := aux_lem_30319 T h hG (aux_lem_23404 1) (d := e p 1) (by simp [aux_sym_928])
    have n0 : 0 ≤ aux_sym_6129 (aux_sym_10856 T (span (ZMod p) {e p 0})) (T.aux_sym_8744.aux_sym_4638 (aux_sym_1399 D η l G (finsuppDef_53 p 1))) := by
      rw [H1]
      exact aux_le_lem_9837 T h hG
        ((span_singleton_le_iff_mem _ _).2 (aux_sym_2718 1 0 one_ne_zero z)) inf_le_right
    linarith [aux_sym_6440.aux_sym_9799.aux_le_lem_6218 o (aux_sym_10856 T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact aux_lem_16798 T h hG inf_le_right inf_le_right aux_sym_9204
  · have h_step_35356 : span (ZMod p) {e p 0 + e p 1} ≤ aux_sym_7833 p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (aux_mem_lem_593 z) (aux_mem_lem_593 w))
    rw [aux_eq_lem_14839 T h hG h_step_35356 (m 1 w) (zmod_eq_lem_73 (φ := finsuppDef_53 p 0) (by simp [aux_sym_928]) (by simp [aux_sym_928])),
      aux_eq_lem_14839 T h hG (m 0 z) (m 1 w) aux_sym_2866, aux_lem_20234]
  · have aux_sym_3346 := (sup_comm _ _).trans (linear_map_eq_of_submodule_zmod_lem inf_le_right (aux_sym_2718 1 0 one_ne_zero z)
      (φ := finsuppDef_53 p 0 + finsuppDef_53 p 1) (by simp [aux_sym_928]))
    have h_step_41029 : LinearMap.ker (finsuppDef_53 p 0 + finsuppDef_53 p 1) ⊓ aux_sym_7833 p 2 ⊓ (LinearMap.ker (finsuppDef_53 p 1) ⊓ aux_sym_7833 p 2)
        = LinearMap.ker (finsuppDef_53 p 0) ⊓ aux_sym_7833 p 2 ⊓ (LinearMap.ker (finsuppDef_53 p 1) ⊓ aux_sym_7833 p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [h_step_40709, H1, H0, aux_lem_12526 T h hG inf_le_right inf_le_right,
      aux_lem_12526 T h hG inf_le_right inf_le_right, aux_sym_3346, aux_sym_9204, h_step_41029]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5986

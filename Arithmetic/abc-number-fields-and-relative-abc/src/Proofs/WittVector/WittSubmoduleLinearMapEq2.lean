import Proofs.Submodule.SubmoduleLinearMapZmod11
import Proofs.WittVector.WittSubmoduleZmod
import Proofs.WittVector.WittSubmoduleLinearMap3
import Proofs.Measure.MeasurableMeasureIntegrableEq9

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs6260
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsupp_eq_lem_25 (g : aux_sym_2902 p m) (v : AuxNs5926 p) :
    sumDef_236 g v = Finsupp.linearCombination (AuxNs265 p) (fun l => auxDef_546 (g.1 (aux_sym_253 l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem aux_eq_zero_lem_1049 (g : aux_sym_2902 p m) (v : AuxNs5926 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (aux_sym_253 l) i = 0) : sumDef_236 g v i = 0 := by
  unfold sumDef_236
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [auxDef_546, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_188 {a : aux_sym_7019 p m} (ha : a ∈ AuxNs4096.hyp (1 : aux_sym_2902 p m) 0) : a 0 = 0 := by
  have hle : AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def ringHomZmodPrimeDef (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* aux_sym_7932 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (aux_sym_7932 p)

def aux_sym_269 : AuxNs5926 p →+ (ℕ →₀ aux_sym_7932 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)).toAddMonoidHom

def reduce (g : aux_sym_2902 p m) : (ℕ →₀ aux_sym_7932 p) →ₗ[aux_sym_7932 p] (ℕ →₀ aux_sym_7932 p) :=
  Finsupp.linearCombination (aux_sym_7932 p) fun l => (g.1 (aux_sym_253 l)).mapRange (ringHomZmodPrimeDef p m) (map_zero _)

theorem witt_eq_of_zmod_lem (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : AuxNs265 p)) = ringHomZmodPrimeDef p m x := by
  rw [map_natCast, ringHomZmodPrimeDef, ZMod.castHom_apply, ZMod.natCast_val]

theorem witt_eq_lem_4 (x : AuxNs265 p) (a : aux_sym_7019 p m) :
    aux_sym_269 (x • auxDef_546 a) = WittVector.constantCoeff x • a.mapRange (ringHomZmodPrimeDef p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : AuxNs265 p)) =
      WittVector.constantCoeff x * ringHomZmodPrimeDef p m (a i)
  rw [map_mul, witt_eq_of_zmod_lem]

theorem aux_lem_1430 (g : aux_sym_2902 p m) (v : AuxNs5926 p) : aux_sym_269 (sumDef_236 g v) =
    reduce g (aux_sym_269 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsupp_eq_lem_25]
  | add v w aux_sym_6589 hw =>
    rw [finsupp_eq_lem_25, map_add, ← finsupp_eq_lem_25,
      ← finsupp_eq_lem_25, map_add, aux_sym_6589, hw, map_add, map_add]
  | single l x =>
    rw [sumDef_236, Finsupp.sum_single_index (by rw [zero_smul]), witt_eq_lem_4]
    simp [aux_sym_269, reduce, Finsupp.linearCombination_single]

theorem aux_lem_17040 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) :
    reduce g (a.mapRange (ringHomZmodPrimeDef p m) (map_zero _)) =
        (g.1 a).mapRange (ringHomZmodPrimeDef p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have h_step_13455 : (Finsupp.single l r : aux_sym_7019 p m) = r • aux_sym_253 l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, h_step_13455, map_smul]
    ext i
    simp

theorem aux_injective_lem_304 (g : aux_sym_2902 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have h_step_14939 : (g⁻¹).1 (g.1 (aux_sym_253 l)) = aux_sym_253 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have h_step_13455 : reduce g (Finsupp.single l b) =
        b • (g.1 (aux_sym_253 l)).mapRange (ringHomZmodPrimeDef p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_step_13455, map_smul, aux_lem_17040, h_step_14939, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_iff_lem (x : AuxNs265 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem aux_lem_9191 (g : aux_sym_2902 p m) {v : AuxNs5926 p} (aux_sym_6589 : v.auxDef_149) :
    (sumDef_236 g v).auxDef_149 := by
  obtain ⟨l, hl⟩ := aux_sym_6589
  have aux_sym_8036 : aux_sym_269 v ≠ 0 := fun h =>
    (witt_iff_lem _).1 hl (by simpa [aux_sym_269] using DFunLike.congr_fun h l)
  have hne' : aux_sym_269 (sumDef_236 g v) ≠ 0 := by
    rw [aux_lem_1430]
    exact fun h => aux_sym_8036 (aux_injective_lem_304 g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_iff_lem _).2 (by simpa [aux_sym_269] using hi)⟩

end AuxNs6260

open AuxNs6260 in
theorem aux_lem_14954 : AuxNs6260 := by
  intro p _ m g v i aux_sym_10642 _ h_step_27897 aux_sym_6589
  refine ⟨aux_eq_zero_lem_1049 g v 0 fun l hl => ?_, aux_lem_9191 g aux_sym_6589,
    aux_eq_zero_lem_1049 g v i, fun c => ?_⟩
  · have h_step_17229 : l ≠ 0 := by
      rintro rfl
      exact hl aux_sym_10642
    have hmem : aux_sym_253 l ∈ AuxNs4096.hyp (1 : aux_sym_2902 p m) 0 := Submodule.subset_span ⟨l, h_step_17229, rfl⟩
    refine aux_eq_zero_lem_188 ?_
    rw [← h_step_27897]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsupp_eq_lem_25, map_smul]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1029
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem aux_eq_lem_9784 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k) = S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 _ k), S.aux_eq_lem_15536 ok.pf aux_lem_29658 hk]

theorem aux_lem_31231 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) k)) := by
  rw [aux_eq_lem_9784 S ok ι i hk]
  exact ((S.aux_sym_10068 ok.pf hk).eqv.aux_sym_35 aux_lem_19671).aux_sym_7447 (of_finset_lem_47 (Finset.mem_singleton_self _))

end AuxNs1029

theorem aux_lem_31062 : AuxNs1029 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨AuxNs1029.aux_lem_31231 S ok ι i hk, ?_⟩
  rw [aux_sym_251, ← aux_eq_lem_2083]
  exact AuxNs1029.aux_lem_31231 S ok ι i le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_253)

namespace AuxNs4194

theorem finsupp_eq_of_zmod_lem_4 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : aux_sym_7019 p m) = a • aux_sym_253 k := by
  simp [aux_sym_253, Finsupp.smul_single]

end AuxNs4194

open AuxNs4152 AuxNs4194 in
theorem aux_lem_12085 : AuxNs4194 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => zmodListDef l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, zmodListDef,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsupp_eq_of_zmod_lem_4 l _⟩
  · intro l
    rw [sum_eq_of_list_lem_14, Finset.sum_map_toList w.support fun i =>
        wittListSumDef (zmodListDef (m := m) i (t i) (m + 1))]
    simp only [witt_finsupp_lem_2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2766

open AuxNs3538

theorem aux_lem_9340 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} (h : aux_sym_4202) {x y : W.M.F} {c : ℝ}
    (hn : aux_sym_7087 x y c) : aux_sym_7087 (h • x) (h • y) c :=
  (aux_iff_lem_240 (W.fld_1840 h)).2 hn

theorem of_prime_lem_28 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : aux_sym_4202} {g : aux_sym_2902 p m} {i k c : ℕ}
    {w : AuxNs5926 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (aux_sym_253 k) i = 0)
    (h_step_10227 : aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m)) = aux_sym_4243 ι (g.1 (aux_sym_253 k))) :
    let a : aux_sym_7019 p m := (p : ZMod (p ^ (m + 1))) ^ c • aux_sym_253 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ aux_decl_574 h (aux_sym_4243 ι a) = aux_sym_4243 ι (g.1 a) := by
  intro a
  have aux_sym_6142 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm aux_sym_6142), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact aux_eq_zero_lem_198 hH (off 0 (Ne.symm aux_sym_6142))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, aux_sym_4243, aux_sym_1256.aux_eq_lem_4425]
    funext ω
    have e := congrFun h_step_10227 ω
    simp only [aux_decl_574, Function.comp_apply, aux_sym_4243] at e ⊢
    rw [e]

end AuxNs2766

open AuxNs2766 AuxNs3538 in
theorem aux_lem_25780 : AuxNs2766 := by
  intro lim aux_sym_4681 h_step_30211 hz h_step_41012 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs aux_sym_8999
      hw0 hwi hg0 hH
    h_step_27897 h_step_18435 hfix
  obtain ⟨u, hu, huw⟩ := aux_sym_4681 p m w
  have aux_sym_2772 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      aux_decl_574 h (aux_sym_4243 ι l.1) = aux_sym_4243 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact of_prime_lem_28 hw0 hwi hk hH (h_step_27897 k hk).1 (h_step_27897 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_step_19278 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (aux_sym_2772 y hy).2.2.1
  have hc' : (wittListSumDef u').aux_decl_141 (m + 1) (sumDef_236 g w) :=
    aux_lem_1299 (aux_lem_413 (of_list_lem_11 g u)) (aux_lem_19525 g huw)
  have step : ∀ E, h • aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u)) =
      aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u')) :=
    fun E => by
      have e := h_step_30211 hz h_step_41012 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (listDef_31 E u) hs aux_sym_8999
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact aux_sym_2772 y hy) h_step_18435 hfix
      rw [e]
      simp [u', listDef_31, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (aux_sym_2772 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumDef_236 g w) h_step_19278 hc'
  have t₁ : eventuallyFilterDef_6 p (fun E => aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u')))
      (h • aux_sym_2222 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact aux_lem_9340 h ((aux_iff_lem_240 hφ).2 (hE.smul _))⟩
  have t₂ : eventuallyFilterDef_6 p (fun E => aux_sym_2222 hφ (X.a s • X.aux_sym_9569 E (listDef_31 E u')))
      (aux_sym_2222 hφ (X.a s • O.pt (sumDef_236 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (aux_iff_lem_240 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1272
open aux_sym_1256
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]

private theorem aux_lem_14808 {I : Finset aux_sym_247} {x x' : W.M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') {U : W.M.Sub Unit} (hU : U ∈ finsetDef_246 W I) : aux_sym_6440.AuxNs6352 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, AuxNs6681 I y → ∀ a, aux_sym_3844.aux_sym_6360 (U ⊓ y.step a) =
      aux_sym_3844.aux_sym_6360 U * aux_sym_3844.aux_sym_6360 (y.step a) := fun hy a => by
    have := eq_of_finset_lem_389 hU (hy.aux_sym_90 hd.symm a)
    rwa [AuxStruct26.Sub.aux_eq_lem_16223, inf_comm, mul_comm] at this
  rw [aux_sym_6440.AuxNs6352, aux_eq_lem_5841 (indep hx), aux_eq_lem_5841 (indep hx'), h.aux_sym_181]
  ring

private theorem aux_lem_19155 {I : Finset aux_sym_247} {x x' : W.M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') {S : W.M.Sub Unit} (hS : AuxNs5562 W I S) : aux_sym_6440.AuxNs6352 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      aux_sym_6440.AuxNs6352 x x' U ↔ aux_sym_6440.AuxNs6352 (x.aux_sym_366 (-x.aux_sym_181)) (x'.aux_sym_366 (-(-x.aux_sym_181))) U :=
          fun {U} => by
    rw [aux_sym_6440.AuxNs6352, aux_sym_6440.AuxNs6352, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_12527]
    constructor <;> intro e <;> linarith
  have mass : aux_sym_127 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (aux_sym_3844.aux_lem_3654 (h.aux_sym_366 _) ?_
      (fun U hU => shift.1 (aux_lem_14808 h hx hx' hU)) hS)
  rw [aux_sym_6440.aux_eq_lem_11344, mass]
  ring

end AuxNs1272

theorem aux_lem_1036 : AuxNs1272 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up aux_sym_9054
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.aux_sym_2611]
  obtain ⟨d, on⟩ := S.aux_exists_lem_318 ok hN
  exact fun t => AuxNs1272.aux_lem_19155 n.aux_sym_2786 up aux_sym_9054 (on.aux_sym_90 aux_lem_20689 t)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

theorem aux_lem_3560 : primeDef_173 := by
  intro p _ _ W h
  refine ⟨fun x y => AuxStruct53.aux_eq_lem_10995 _ h x y, fun n x hu hd hx => ?_⟩
  have aux_sym_4773 := aux_sym_3844.aux_lem_13510 _ (W.fld_1840 h Unit) n.aux_sym_2786 hx
  change aux_sym_6440.AuxNs5301 (h • n.up) (h • n.aux_sym_9054) (h • x) at aux_sym_4773
  rwa [hu, hd] at aux_sym_4773

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413)

namespace AuxNs5755

theorem aux_eq_lem_8815 {L : Type} [aux_sym_7861 L] {x y : aux_sym_6440 L} (h : aux_sym_7087 x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end AuxNs5755

theorem aux_lem_4005 : AuxNs5755 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk aux_sym_10934 h
  obtain ⟨o₁, aux_sym_6252, -, h_step_6862, h_step_9302⟩ := S.aux_le_lem_3198 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, aux_sym_4422, -, h_step_24966, -⟩ := S.aux_le_lem_3198 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) j) =
      S.G (aux_sym_9676 U) (m + 1) j (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) :=
    fun j hj => (S.aux_eq_lem_9022 (aux_lem_21026 _ _)).trans (S.aux_eq_lem_15536 ok.pf aux_lem_29658 hj)
  have h_step_19418 : ∀ j ≤ m + 1, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i}
      (S.G (aux_sym_9676 U) (m + 1) j (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m))) := by
    intro j hj
    have := ((S.aux_sym_10068 ok.pf hj).eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := i))).on aux_lem_10693.ge
    simpa [aux_sym_1256.aux_sym_788.aux_sym_7508, aux_sym_1256.aux_sym_788.aux_decl_51] using this
  have top : S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) =
      S.G (aux_sym_9676 U) (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) :=
    (congrArg _ (aux_eq_lem_2083 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : AuxNs5727 W.M := ⟨_, o₁, aux_sym_6252⟩
  let n₂ : AuxNs5727 W.M := ⟨_, o₂, aux_sym_4422⟩
  obtain ⟨x₁, y₁⟩ := aux_sym_10934 n₁ (h_step_19418 _ le_rfl) h_step_6862
  obtain ⟨x₂, y₂⟩ := aux_sym_10934 n₂ (h_step_19418 _ hk) h_step_24966
  have base : aux_sym_7087 (x ⊞₂ S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1)
      (aux_sym_4243 ι (aux_sym_253 i)))
      (y ⊞₂ S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1)
          (aux_sym_4243 ι (aux_sym_253 i))) 0 := by
    rw [h]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  have aux_sym_6609 := aux_sym_7087.aux_lem_114 aux_sym_6252 (aux_sym_6252.aux_lem_29127 x₁ (h_step_9302 k hk))
      (aux_sym_6252.aux_lem_29127 y₁ (h_step_9302 k hk)) base
  exact AuxNs5755.aux_eq_lem_8815 (aux_sym_6609.aux_lem_114 aux_sym_4422 x₂ y₂)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36

end

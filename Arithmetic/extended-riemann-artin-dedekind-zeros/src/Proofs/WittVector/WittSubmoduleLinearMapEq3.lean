module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_10207.AuxNs2450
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
    aux_sym_269 (x • auxDef_546 a) = WittVector.constantCoeff x • a.mapRange (ringHomZmodPrimeDef p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : AuxNs265 p)) = WittVector.constantCoeff x * ringHomZmodPrimeDef p m (a i)
  rw [map_mul, witt_eq_of_zmod_lem]

theorem aux_lem_1430 (g : aux_sym_2902 p m) (v : AuxNs5926 p) : aux_sym_269 (sumDef_236 g v) = reduce g (aux_sym_269 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsupp_eq_lem_25]
  | add v w aux_sym_6589 hw =>
    rw [finsupp_eq_lem_25, map_add, ← finsupp_eq_lem_25,
      ← finsupp_eq_lem_25, map_add, aux_sym_6589, hw, map_add, map_add]
  | single l x =>
    rw [sumDef_236, Finsupp.sum_single_index (by rw [zero_smul]), witt_eq_lem_4]
    simp [aux_sym_269, reduce, Finsupp.linearCombination_single]

theorem aux_lem_17040 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) :
    reduce g (a.mapRange (ringHomZmodPrimeDef p m) (map_zero _)) = (g.1 a).mapRange (ringHomZmodPrimeDef p m) (map_zero _) := by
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
    have h_step_13455 : reduce g (Finsupp.single l b) = b • (g.1 (aux_sym_253 l)).mapRange (ringHomZmodPrimeDef p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_step_13455, map_smul, aux_lem_17040, h_step_14939, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_iff_lem (x : AuxNs265 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem aux_lem_9191 (g : aux_sym_2902 p m) {v : AuxNs5926 p} (aux_sym_6589 : v.auxDef_149) : (sumDef_236 g v).auxDef_149 := by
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

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36

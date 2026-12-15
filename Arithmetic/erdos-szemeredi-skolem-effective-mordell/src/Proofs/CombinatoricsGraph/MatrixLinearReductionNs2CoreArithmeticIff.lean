module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

open Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem core_arithmetic_iff_lem_1022 {l l' : ℕ} : val_iff_lem_8 q l = val_iff_lem_8 q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem combinatorics_graph_iff_lem_426 (hq : 2 ≤ q) {l : ℕ} {ω ω' : towerBound} : artinGaloisDef_50 q l ω = artinGaloisDef_50 q l ω' ↔ ω (val_iff_lem_8 q l) = ω' (val_iff_lem_8 q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [artinGaloisDef_50, artinGaloisDef_50, h]⟩
  have lt : ∀ ω : towerBound, (ω (val_iff_lem_8 q l) : ℕ) < q := fun ω => (ω (val_iff_lem_8 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : towerBound) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => artinGaloisDef_50 q (ι l) ω
theorem supp_zmod_mem_lem (ω : towerBound) (l : ℕ) : ev q ι ω (single l 1) = artinGaloisDef_50 q (ι l) ω := by simp [ev]
theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ω ω' : towerBound} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (val_iff_lem_8 q (ι l)) = ω' (val_iff_lem_8 q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [artinGaloisDef_50, h l hl]

open Classical in
def IsZmodZmodExistsPred (ω : towerBound) (x : ℕ → ZMod q) : towerBound := fun n =>
  if h : ∃ l, val_iff_lem_8 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem zmod_le_lem_80 (ω : towerBound) (x : ℕ → ZMod q) {n : CombinatoricsGraphNs16} (h : ∀ l, val_iff_lem_8 q (ι l) ≠ n) : IsZmodZmodExistsPred ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem combinatorics_graph_eq_of_zmod_lem_152 (hq : 2 ≤ q) (ω : towerBound) (x : ℕ → ZMod q) (l : ℕ) : artinGaloisDef_50 q (ι l) (IsZmodZmodExistsPred ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', val_iff_lem_8 q (ι l') = val_iff_lem_8 q (ι l) := ⟨l, rfl⟩
  have size : ConvexMeasureTypeclass.size (val_iff_lem_8 q (ι l)) = q := Nat.sub_add_cancel hq
  rw [artinGaloisDef_50, IsZmodZmodExistsPred, dite_eq_left h, ι.injective (core_arithmetic_iff_lem_1022.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem combinatorics_graph_eq_lem_324 (hq : 2 ≤ q) {ω ω' : towerBound} (h : ∀ l, artinGaloisDef_50 q (ι l) ω = artinGaloisDef_50 q (ι l) ω')
    (h' : ∀ n, (∀ l, val_iff_lem_8 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, val_iff_lem_8 q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (combinatorics_graph_iff_lem_426 hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) : towerBound := IsZmodZmodExistsPred ι ω fun l => ev q ι ω (f (single l 1))
theorem combinatorics_graph_eq_of_zmod_lem_60 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [supp_zmod_mem_lem, pull, combinatorics_graph_eq_of_zmod_lem_152 ι hq]
theorem zmod_le_lem_52 (hq : 2 ≤ q) (ω : towerBound) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  combinatorics_graph_eq_lem_324 ι hq (fun l => by rw [← supp_zmod_mem_lem, combinatorics_graph_eq_of_zmod_lem_60 ι hq, Module.End.one_apply, supp_zmod_mem_lem]) fun _ => zmod_le_lem_80 ι _ _
theorem combinatorics_graph_eq_of_zmod_lem_120 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine combinatorics_graph_eq_lem_324 ι hq (fun l => ?_) fun n hn => ?_
  · rw [← supp_zmod_mem_lem, ← supp_zmod_mem_lem, combinatorics_graph_eq_of_zmod_lem_60 ι hq, combinatorics_graph_eq_of_zmod_lem_60 ι hq, combinatorics_graph_eq_of_zmod_lem_60 ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, zmod_le_lem_80 ι _ _ hn, zmod_le_lem_80 ι _ _ hn, zmod_le_lem_80 ι _ _ hn]

def arithmeticAction (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm towerBound where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← combinatorics_graph_eq_of_zmod_lem_120 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact zmod_le_lem_52 ι hq ω
      right_inv ω := by rw [← combinatorics_graph_eq_of_zmod_lem_120 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact zmod_le_lem_52 ι hq ω }
  map_one' := Equiv.ext (zmod_le_lem_52 ι hq)
  map_mul' g h := Equiv.ext (combinatorics_graph_eq_of_zmod_lem_120 ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem combinatorics_graph_eq_of_zmod_lem_130 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : towerBound) (a : ℕ →₀ ZMod q) :
    ev q ι ((arithmeticAction ι hq g).symm ω) a = ev q ι ω (g a) := combinatorics_graph_eq_of_zmod_lem_60 ι hq _ ω a
theorem combinatorics_graph_eq_of_zmod_lem_96 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : towerBound) {n : CombinatoricsGraphNs16}
    (h : ∀ l, val_iff_lem_8 q (ι l) ≠ n) : (arithmeticAction ι hq g).symm ω n = ω n :=
  zmod_le_lem_80 ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem combinatorics_graph_eq_of_supp_zmod_lem (hq : 2 ≤ q) {π : Equiv.Perm towerBound} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (forms : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, val_iff_lem_8 q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (log_eventually_lem_8 : ∀ l ∉ T, g (single l 1) = single l 1) (sum_ne_zero_of_abs_lem : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => val_iff_lem_8 q (ι l)) := by
  refine Renaming.core_arithmetic_eq_lem_90 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, val_iff_lem_8 q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (combinatorics_graph_iff_lem_426 hq).1 ?_
      rw [← supp_zmod_mem_lem, forms, log_eventually_lem_8 l fun hl => hn (Finset.mem_image_of_mem _ hl), supp_zmod_mem_lem]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (combinatorics_graph_iff_lem_426 hq).1 ?_
    rw [← supp_zmod_mem_lem, ← supp_zmod_mem_lem, forms, forms]
    exact combinatorics_graph_eq_of_supp_zmod_lem_2 ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (sum_ne_zero_of_abs_lem l hl hk)⟩

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2

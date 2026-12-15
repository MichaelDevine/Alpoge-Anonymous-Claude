module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

open Finsupp

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem combinatorics_graph_iff_lem_296 (hq : 2 ≤ q) (l : ℕ) : ConvexMeasureTypeclass.size (val_iff_lem_8 q l) = q := by
  simp [val_iff_lem_8, ConvexMeasureTypeclass.size]; omega

theorem core_arithmetic_iff_lem_1022 {l l' : ℕ} : val_iff_lem_8 q l = val_iff_lem_8 q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem combinatorics_graph_iff_lem_426 (hq : 2 ≤ q) {l : ℕ} {ω ω' : towerBound} :
    artinGaloisDef_50 q l ω = artinGaloisDef_50 q l ω' ↔ ω (val_iff_lem_8 q l) = ω' (val_iff_lem_8 q l) := by
  have h (ω : towerBound) : (ω (val_iff_lem_8 q l) : ℕ) < q := (ω (val_iff_lem_8 q l)).isLt.trans_eq (combinatorics_graph_iff_lem_296 hq l)
  simp only [artinGaloisDef_50, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : towerBound) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => artinGaloisDef_50 q (ι l) ω

theorem supp_zmod_mem_lem (ω : towerBound) (l : ℕ) : ev q ι ω (single l 1) = artinGaloisDef_50 q (ι l) ω := by simp [ev]

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {ω ω' : towerBound} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (val_iff_lem_8 q (ι l)) = ω' (val_iff_lem_8 q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [artinGaloisDef_50, h l hl]

open Classical in
def IsZmodZmodExistsPred (ω : towerBound) (x : ℕ → ZMod q) : towerBound := fun n =>
  if h : ∃ l, val_iff_lem_8 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem zmod_le_lem_80 (ω : towerBound) (x : ℕ → ZMod q) {n : CombinatoricsGraphNs16} (h : ∀ l, val_iff_lem_8 q (ι l) ≠ n) :
    IsZmodZmodExistsPred ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem combinatorics_graph_eq_of_zmod_lem_152 (hq : 2 ≤ q) (ω : towerBound) (x : ℕ → ZMod q) (l : ℕ) :
    artinGaloisDef_50 q (ι l) (IsZmodZmodExistsPred ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', val_iff_lem_8 q (ι l') = val_iff_lem_8 q (ι l) := ⟨l, rfl⟩
  simp only [artinGaloisDef_50, IsZmodZmodExistsPred, dite_eq_left e, ι.injective (core_arithmetic_iff_lem_1022.1 e.choose_spec), Fin.val_ofNat,
    combinatorics_graph_iff_lem_296 hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem combinatorics_graph_eq_lem_324 (hq : 2 ≤ q) {ω ω' : towerBound} (h : ∀ l, artinGaloisDef_50 q (ι l) ω = artinGaloisDef_50 q (ι l) ω')
    (h' : ∀ n, (∀ l, val_iff_lem_8 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, val_iff_lem_8 q (ι l) = n
  exacts [e.choose_spec ▸ (combinatorics_graph_iff_lem_426 hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) : towerBound :=
  IsZmodZmodExistsPred ι ω fun l => ev q ι ω (f (single l 1))

theorem combinatorics_graph_eq_of_zmod_lem_60 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, combinatorics_graph_eq_of_zmod_lem_152 ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem zmod_le_lem_52 (hq : 2 ≤ q) (ω : towerBound) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  combinatorics_graph_eq_lem_324 ι hq (fun l => by rw [← supp_zmod_mem_lem, combinatorics_graph_eq_of_zmod_lem_60 ι hq, Module.End.one_apply, supp_zmod_mem_lem])
    fun n hn => zmod_le_lem_80 ι ω _ hn

theorem combinatorics_graph_eq_of_zmod_lem_120 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : towerBound) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  combinatorics_graph_eq_lem_324 ι hq (fun l => by simp only [← supp_zmod_mem_lem, combinatorics_graph_eq_of_zmod_lem_60 ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, zmod_le_lem_80 ι _ _ hn]

def arithmeticAction (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm towerBound where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← combinatorics_graph_eq_of_zmod_lem_120 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact zmod_le_lem_52 ι hq ω
      right_inv ω := by
        rw [← combinatorics_graph_eq_of_zmod_lem_120 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact zmod_le_lem_52 ι hq ω }
  map_one' := Equiv.ext (zmod_le_lem_52 ι hq)
  map_mul' g h := Equiv.ext (combinatorics_graph_eq_of_zmod_lem_120 ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem combinatorics_graph_eq_of_zmod_lem_130 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : towerBound)
    (a : ℕ →₀ ZMod q) : ev q ι ((arithmeticAction ι hq g).symm ω) a = ev q ι ω (g a) := combinatorics_graph_eq_of_zmod_lem_60 ι hq _ ω a

theorem combinatorics_graph_eq_of_zmod_lem_96 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : towerBound) {n : CombinatoricsGraphNs16}
    (h : ∀ l, val_iff_lem_8 q (ι l) ≠ n) : (arithmeticAction ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from zmod_le_lem_80 ι ω _ h

theorem combinatorics_graph_eq_of_supp_zmod_lem (hq : 2 ≤ q) {π : Equiv.Perm towerBound} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (forms : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, val_iff_lem_8 q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (log_eventually_lem_8 : ∀ l ∉ T, g (single l 1) = single l 1)
    (sum_ne_zero_of_abs_lem : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => val_iff_lem_8 q (ι l)) := by
  classical
  set I := T.image fun l => val_iff_lem_8 q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, val_iff_lem_8 q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (combinatorics_graph_iff_lem_426 hq).1 ?_
      rw [← supp_zmod_mem_lem, ← supp_zmod_mem_lem, forms, log_eventually_lem_8 l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [PlacedTensorLiouville.coreArithmeticDef_826, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let absDef_574 : towerBound := fun n => if n ∈ I then π ω' n else π ω n
  have h_step_hyp_33458 : π.symm absDef_574 = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (combinatorics_graph_iff_lem_426 hq).1 ?_
      rw [← supp_zmod_mem_lem, forms, combinatorics_graph_eq_of_supp_zmod_lem_2 (ω' := π ω') ι fun k hk => ?_, ← forms, supp_zmod_mem_lem,
        Equiv.symm_apply_apply]
      · unfold artinGaloisDef_50; rw [h _ hn]
      · have h_mem_hyp_2954 : val_iff_lem_8 q (ι k) ∈ I := Finset.mem_image_of_mem _ (sum_ne_zero_of_abs_lem l hl hk)
        simp only [absDef_574, h_mem_hyp_2954, ↓reduceIte]
    · rw [hoff absDef_574 n hn]; simpa [absDef_574, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [absDef_574, hm] using
    (congrFun (show absDef_574 = π ω by rw [← h_step_hyp_33458, Equiv.apply_symm_apply]) m).symm

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2

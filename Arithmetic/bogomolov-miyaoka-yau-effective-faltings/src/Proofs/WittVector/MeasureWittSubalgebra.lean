module

public import Proofs.WittVector.MeasureWittSubmodule
import Proofs.Finset.SubalgebraFinsetCoeffIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → AuxNs5727 M) (D : ℕ)

def aux_sym_6707 (w : ZMod (p ^ n)) : (aux_sym_340 M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def zmodDef_163 (w : ZMod (p ^ n)) (τ : K) : (aux_sym_340 M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * aux_sym_6707 L D w * (L 0).tor p D (Units.mk0 τ h)
def aux_decl_711 (ξ : WittVector p K) : (aux_sym_340 M)ˣ :=
  (List.ofFn fun j : Fin n => zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem eq_of_zmod_lem_83 (w : ZMod (p ^ n)) : zmodDef_163 L D w 0 = 1 := dite_eq_left rfl

theorem eq_of_zmod_lem_377 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (algHomDef_149 Φ).toMonoidHom (zmodDef_163 L D w τ) = zmodDef_163 (fun z => (L z).map h) D w τ := by
  unfold zmodDef_163 aux_sym_6707
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, AuxNs5727.aux_eq_lem_6581 _ h]

private def subalgebraDef_15 : Subalgebra K (aux_sym_340 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).AuxNs4985 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).AuxNs6352 T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.aux_sym_62 T).smul a⟩

private theorem aux_mem_lem_189 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).aux_sym_262 f ∈ subalgebraDef_15 L :=
  ⟨fun _ h => (h z f).symm, fun _ h => AuxNs5727.aux_lem_17870 (h z) f⟩

private theorem aux_mem_lem_1563 {G : AuxStruct56 M} (hπ : ∀ a, G.π a ∈ subalgebraDef_15 L) (x : aux_sym_340 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ subalgebraDef_15 L) : x ∈ subalgebraDef_15 L := by
  refine ⟨fun φ hφ => AuxNs2227.aux_eq_lem_14838 G fun a b => ?_, fun T hT => G.aux_lem_25929 fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem zmod_eq_lem_33 (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054) : ∃ G : AuxStruct56 M, (∀ i, G.π i = (L 0).aux_sym_297 p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (zmodDef_163 L D w (τ j)).1) c) ∧
      ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (zmodDef_163 L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).aux_lem_31239 hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, aux_sym_9588, -, aux_sym_9148⟩ := (L (w * 2⁻¹)).aux_lem_31239 hp D
  have aux_sym_1626 : ∀ i, G'.aux_sym_117 i = G.aux_sym_117 i := fun i => by rw [lt, aux_sym_9148, hL]
  have hπ : ∀ a, G.π a ∈ subalgebraDef_15 L := fun a => π a ▸ aux_mem_lem_189 L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.aux_sym_262 fun i => (t : K) ^ i := fun t => (fn _).symm
  have aux_sym_5695 : ∀ (u : (aux_sym_340 M)ˣ) (f : K → (aux_sym_340 M)ˣ), u.1 ∈ subalgebraDef_15 L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine SubalgebraFinsetNs.aux_exists_lem_513 (f := fun t => (f t).1) (aux_mem_lem_1563 L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact SubalgebraFinsetNs.aux_eq_lem_13809 up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact SubalgebraFinsetNs.aux_lem_24430 up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have aux_sym_9323 : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have h_step_40116 : ((L 0).tor p D (-1)).1 = G.aux_sym_262 s := by simp only [tor, s]
  have h_step_50957 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.aux_sym_262 s := by
    simp only [AuxNs5727.aux_eq_lem_13575, aux_sym_9588, s]
  have val : (aux_sym_6707 L D w).1 = G'.aux_sym_262 s * G.aux_sym_262 s := by rw [aux_sym_6707, Units.val_mul, h_step_40116, h_step_50957]
  have val' : (aux_sym_6707 L D w)⁻¹.1 = G.aux_sym_262 s * G'.aux_sym_262 s := by
    rw [aux_sym_6707, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, h_step_40116, h_step_50957]
  have mem₀ : G.aux_sym_262 s ∈ subalgebraDef_15 L := fn s ▸ aux_mem_lem_189 L 0 _
  have mem₁ : G'.aux_sym_262 s ∈ subalgebraDef_15 L := aux_sym_9588 s ▸ aux_mem_lem_189 L _ _
  have block : ∀ a b, G.π a * (aux_sym_6707 L D w).1 * G.π b = s b • (G.π a * G'.aux_sym_262 s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.aux_sym_262 s), G.aux_eq_lem_16435, mul_smul_comm]
  have h_step_39882 : ∀ a b, G.π a * (aux_sym_6707 L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.aux_sym_262 s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.aux_eq_lem_7838, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine aux_sym_5695 (aux_sym_6707 L D w) (zmodDef_163 L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (eq_of_zmod_lem_83 L D w)
      fun t ht => dite_eq_right ht
    · rw [block, SubalgebraFinsetNs.aux_eq_zero_lem_1578 aux_sym_1626 s h, _root_.smul_zero]
    · rw [block, SubalgebraFinsetNs.aux_eq_lem_11003 aux_sym_1626, smul_smul, aux_sym_9323, one_smul]
  · refine aux_sym_5695 (aux_sym_6707 L D w)⁻¹ (fun t => (zmodDef_163 L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [eq_of_zmod_lem_83, inv_one]) fun t ht => ?_
    · rw [h_step_39882, SubalgebraFinsetNs.aux_eq_zero_lem_1578 aux_sym_1626 s h, _root_.smul_zero]
    · rw [h_step_39882, SubalgebraFinsetNs.aux_eq_lem_11003 aux_sym_1626, smul_smul, aux_sym_9323, one_smul]
    · rw [zmodDef_163, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem coeff_of_witt_subalgebra_lem {N : AuxNs5727 M} {G : AuxStruct56 M} (π : ∀ i, G.π i = N.aux_sym_297 p D i) {A : Subalgebra K (aux_sym_340 M)}
    {F : (Fin n → K) → aux_sym_340 M} {c : MvPowerSeries (Fin n) (aux_sym_340 M)} (h : SubalgebraFinsetNs.AuxNs4335 G A F c)
    {f : WittVector p K → aux_sym_340 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    AuxNs427 N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, SubalgebraFinsetNs.hom, Finset.sum_mul, smul_mul_assoc, wittCoeffProdDef_2] using h.poly _ a k

theorem aux_eq_lem_14090 : aux_decl_711 L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), eq_of_zmod_lem_83]
set_option linter.unusedSectionVars false in
theorem eq_of_witt_coeff_lem_3 {ξ aux_sym_444 : WittVector p K} (h : ∀ j < n, ξ.coeff j = aux_sym_444.coeff j) : aux_decl_711 L D ξ = aux_decl_711 L D aux_sym_444 :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem eq_of_witt_lem_18 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (ξ : WittVector p K) :
    Units.map (algHomDef_149 Φ).toMonoidHom (aux_decl_711 L D ξ) = aux_decl_711 (fun z => (L z).map h) D ξ := by
  rw [aux_decl_711, aux_decl_711, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => eq_of_zmod_lem_377 L D h _ _)
theorem aux_lem_2543 (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054) : ∃ co aux_sym_9011 : (Fin n →₀ ℕ) → aux_sym_340 M,
    AuxNs427 (L 0) D (fun ξ => (aux_decl_711 L D ξ).1) co ∧ AuxNs427 (L 0) D (fun ξ => (aux_decl_711 L D ξ)⁻¹.1) aux_sym_9011 ∧
    (∀ φ, (∀ z, (L z).AuxNs4985 φ) → (∀ ξ, Commute φ (aux_decl_711 L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (aux_sym_9011 I)) ∧
    ∀ T, (∀ z, (L z).AuxNs6352 T) →
      (∀ ξ, Stab (aux_decl_711 L D ξ).1 T ∧ Stab (aux_decl_711 L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (aux_sym_9011 I) T := by
  obtain ⟨G, π, aux_sym_5695⟩ := zmod_eq_lem_33 L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := SubalgebraFinsetNs.prod_exists_of_list_lem (G := G) (A := subalgebraDef_15 L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (aux_sym_5695 _ j).1
  obtain ⟨c', hc'⟩ := SubalgebraFinsetNs.prod_exists_of_list_lem (G := G) (A := subalgebraDef_15 L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (aux_sym_5695 _ j).2
  have val : ∀ ξ, (aux_decl_711 L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [aux_decl_711, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (aux_decl_711 L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [aux_decl_711, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, coeff_of_witt_subalgebra_lem D π hc val, coeff_of_witt_subalgebra_lem D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end aux_sym_4249.AuxNs4096

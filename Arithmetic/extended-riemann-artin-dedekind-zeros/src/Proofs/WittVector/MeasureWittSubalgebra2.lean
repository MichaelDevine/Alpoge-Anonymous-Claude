module

public import Proofs.WittVector.MeasureWittSubmodule3
import Proofs.Finset.SubalgebraFinsetCoeffIff2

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
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * aux_sym_6707 L D w * (L 0).tor p D (Units.mk0 τ h)
def aux_decl_711 (ξ : WittVector p K) : (aux_sym_340 M)ˣ :=
  (List.ofFn fun j : Fin n =>
    zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem eq_of_zmod_lem_83 (w : ZMod (p ^ n)) : zmodDef_163 L D w 0 = 1 := by simp [zmodDef_163]

theorem eq_of_zmod_lem_377 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (algHomDef_149 Φ).toMonoidHom (zmodDef_163 L D w τ) = zmodDef_163 (fun z => (L z).map h) D w τ := by
  simp only [zmodDef_163, aux_sym_6707]
  split_ifs <;> simp only [map_mul, map_inv, map_one, AuxNs5727.aux_eq_lem_6581 _ h]

private def subalgebraDef_15 : Subalgebra K (aux_sym_340 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).AuxNs4985 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).AuxNs6352 T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.aux_sym_62 T).smul a⟩

private theorem aux_mem_lem_189 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).aux_sym_262 f ∈ subalgebraDef_15 L :=
  ⟨fun φ h => (h z f).symm, fun T h => AuxNs5727.aux_lem_17870 (h z) f⟩

private theorem aux_mem_lem_1563 {G : AuxStruct56 M} (hπ : ∀ a, G.π a ∈ subalgebraDef_15 L) (x : aux_sym_340 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ subalgebraDef_15 L) : x ∈ subalgebraDef_15 L := by
  refine ⟨fun φ hφ => AuxNs2227.aux_eq_lem_14838 G fun a b => ?_,
    fun T hT => G.aux_lem_25929 fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem zmod_eq_lem_33 (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054) :
    ∃ G : AuxStruct56 M, (∀ i, G.π i = (L 0).aux_sym_297 p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (zmodDef_163 L D w (τ j)).1) c) ∧
      ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (zmodDef_163 L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, aux_sym_875, -, hlt⟩ := (L 0).aux_lem_31239 (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ subalgebraDef_15 L := hπ a ▸ aux_mem_lem_189 L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.aux_sym_262 fun i => (t : K) ^ i := (aux_sym_875 _).symm
  have aux_sym_5695 (v : (aux_sym_340 M)ˣ) (g : K → (aux_sym_340 M)ˣ) (aux_sym_6713 : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (aux_sym_6589 : v.1 ∈ subalgebraDef_15 L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L) (fun τ => (g (τ j)).1) c :=
    SubalgebraFinsetNs.aux_exists_lem_513 (f := fun t => (g t).1) (aux_mem_lem_1563 L hA) hA aux_sym_6589 up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [aux_sym_6713, Units.val_one]
        exact SubalgebraFinsetNs.aux_eq_lem_13809 up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using SubalgebraFinsetNs.aux_lem_24430 up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, aux_sym_7267, -, hlt'⟩ := (L (w * 2⁻¹)).aux_lem_31239 (Fact.out : p.Prime).ne_zero D
  have hh i : G'.aux_sym_117 i = G.aux_sym_117 i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have aux_sym_9323 a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (aux_sym_6707 L D w).1 = G'.aux_sym_262 s * G.aux_sym_262 s := by rw [aux_sym_6707, Units.val_mul, tor, AuxNs5727.aux_eq_lem_13575, aux_sym_7267]; rfl
  have e' : (aux_sym_6707 L D w)⁻¹.1 = G.aux_sym_262 s * G'.aux_sym_262 s := by
    rw [aux_sym_6707, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, AuxNs5727.aux_eq_lem_13575, aux_sym_7267]
    rfl
  have m1 : G.aux_sym_262 s ∈ subalgebraDef_15 L := aux_sym_875 s ▸ aux_mem_lem_189 L 0 _
  have aux_sym_1112 : G'.aux_sym_262 s ∈ subalgebraDef_15 L := aux_sym_7267 s ▸ aux_mem_lem_189 L _ _
  have aux_sym_7739 a b : G.π a * (G'.aux_sym_262 s * G.aux_sym_262 s) * G.π b = s b • (G.π a * G'.aux_sym_262 s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.aux_sym_262 s), G.aux_eq_lem_16435, mul_smul_comm]
  have aux_sym_9105 a b : G.π a * (G.aux_sym_262 s * G'.aux_sym_262 s) * G.π b = s a • (G.π a * G'.aux_sym_262 s * G.π b) := by
    rw [← mul_assoc, G.aux_eq_lem_7838, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.aux_sym_262 s * G.π a) = G.π a := by
    rw [SubalgebraFinsetNs.aux_eq_lem_11003 hh, smul_smul, aux_sym_9323, one_smul]
  exact ⟨aux_sym_5695 _ _ (eq_of_zmod_lem_83 L D w) (fun t ht => by simp [zmodDef_163, ht]) (e ▸ mul_mem aux_sym_1112 m1)
      (fun a b hab => by rw [e, aux_sym_7739, SubalgebraFinsetNs.aux_eq_zero_lem_1578 hh s hab, _root_.smul_zero])
      (fun a => by rw [e, aux_sym_7739, d]) j,
    aux_sym_5695 _ (fun t => (zmodDef_163 L D w t)⁻¹) (by simp [eq_of_zmod_lem_83]) (fun t ht => by simp [zmodDef_163, ht, mul_assoc])
      (e' ▸ mul_mem m1 aux_sym_1112)
      (fun a b hab => by rw [e', aux_sym_9105, SubalgebraFinsetNs.aux_eq_zero_lem_1578 hh s hab, _root_.smul_zero])
      (fun a => by rw [e', aux_sym_9105, d]) j⟩

omit [Fact p.Prime] in
private theorem coeff_of_witt_subalgebra_lem {N : AuxNs5727 M} {G : AuxStruct56 M} (π : ∀ i, G.π i = N.aux_sym_297 p D i)
    {A : Subalgebra K (aux_sym_340 M)}
    {F : (Fin n → K) → aux_sym_340 M} {c : MvPowerSeries (Fin n) (aux_sym_340 M)} (h : SubalgebraFinsetNs.AuxNs4335 G A F c)
    {f : WittVector p K → aux_sym_340 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    AuxNs427 N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, SubalgebraFinsetNs.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, wittCoeffProdDef_2]⟩

theorem aux_eq_lem_14090 : aux_decl_711 L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), eq_of_zmod_lem_83]
set_option linter.unusedSectionVars false in
theorem eq_of_witt_coeff_lem_3 {ξ aux_sym_444 : WittVector p K} (h : ∀ j < n, ξ.coeff j = aux_sym_444.coeff j) :
    aux_decl_711 L D ξ = aux_decl_711 L D aux_sym_444 := by
  simp only [aux_decl_711, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem eq_of_witt_lem_18 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (ξ : WittVector p K) :
    Units.map (algHomDef_149 Φ).toMonoidHom (aux_decl_711 L D ξ) = aux_decl_711 (fun z => (L z).map h) D ξ := by
  simp only [aux_decl_711, map_list_prod, List.map_ofFn, Function.comp_def, eq_of_zmod_lem_377 L D h]
theorem aux_lem_2543 (hL : ∀ z, (L z).aux_sym_9054 = (L 0).aux_sym_9054) : ∃ co aux_sym_9011 : (Fin n →₀ ℕ) → aux_sym_340 M,
    AuxNs427 (L 0) D (fun ξ => (aux_decl_711 L D ξ).1) co ∧ AuxNs427 (L 0) D (fun ξ => (aux_decl_711 L D ξ)⁻¹.1) aux_sym_9011 ∧
    (∀ φ, (∀ z, (L z).AuxNs4985 φ) →
      (∀ ξ, Commute φ (aux_decl_711 L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (aux_sym_9011 I)) ∧
    ∀ T, (∀ z, (L z).AuxNs6352 T) →
      (∀ ξ, Stab (aux_decl_711 L D ξ).1 T ∧ Stab (aux_decl_711 L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (aux_sym_9011 I) T := by
  obtain ⟨G, hπ, h_step_46198⟩ := zmod_eq_lem_33 L D hL
  have val (l : List (aux_sym_340 M)ˣ) : (l.prod : aux_sym_340 M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert SubalgebraFinsetNs.prod_exists_of_list_lem (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (h_step_46198 _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, SubalgebraFinsetNs.AuxNs4335 G (subalgebraDef_15 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert SubalgebraFinsetNs.prod_exists_of_list_lem (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (zmodDef_163 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (h_step_46198 _ j).2
  exact ⟨_, _, coeff_of_witt_subalgebra_lem D hπ hc fun _ => rfl, coeff_of_witt_subalgebra_lem D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end aux_sym_4249.AuxNs4096

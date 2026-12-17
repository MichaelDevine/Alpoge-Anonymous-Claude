module
public import Proofs.Valuation.ValuationPolyPrimeLe
public import Proofs.IntermediateField.IntermediateFieldValuationPoly9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K]

omit [CharP K p] [IsAlgClosed k] in
structure AuxNs6282 (M : AuxNs5611 p k K A) (E : α → A) where
  lift : aux_sym_360 k K → M.Lift
  isRegular : ∀ P, M.AuxNs19 E P (lift P)
  fld_2685 : (fun P => (lift P).aux_decl_293 M.coord) ∈ aux_sym_4330 k K

variable {M : AuxNs5611 p k K A} {E : α → A}

omit [CharP K p] in
theorem aux_nonempty_lem_52 [Finite α] (h : ∀ P : aux_sym_360 k K, ∃ φ : M.Lift, M.AuxNs19 E P φ) :
    Nonempty (AuxNs6282 M E) := by
  classical
  obtain ⟨φ₀⟩ := M.fld_789
  let L : aux_sym_360 k K → M.Lift := fun P => if M.AuxNs19 E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.AuxNs19 E P (L P) := fun P => by
    by_cases hP : M.AuxNs19 E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : aux_sym_360 k K | ¬P.1 ((L P).aux_decl_293 M.coord - φ₀.aux_decl_293 M.coord) ≤ 1}.Finite := by
    refine (AuxNs5611.aux_lem_17382 (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (aux_mem_lem_2604 hfin) (aux_mem_lem_2040 (φ₀.aux_decl_293 M.coord)) using 1
  funext P
  simp

namespace AuxNs6282
variable (F : AuxNs6282 M E)

def auxDef_13458 : aux_sym_360 k K → K := fun P => (F.lift P).aux_decl_293 M.coord

omit [CharP K p] in
theorem aux_mem_lem_688 : F.auxDef_13458 ∈ aux_sym_4330 k K := F.fld_2685

def auxDef_5138 (h : K) : k := sumDef_32 k M.aux_sym_363 (h • F.auxDef_13458)

variable (hx : auxDef_12956 k M.aux_sym_363)
include hx

omit [CharP K p] in
theorem aux_eq_lem_14173 (h h' : K) : F.auxDef_5138 (h + h') = F.auxDef_5138 h + F.auxDef_5138 h' := by
  unfold auxDef_5138
  rw [add_smul, aux_eq_lem_758 hx (Submodule.smul_mem _ h F.aux_mem_lem_688) (Submodule.smul_mem _ h' F.aux_mem_lem_688)]

omit [CharP K p] in
theorem aux_eq_lem_12435 (c : k) (h : K) : F.auxDef_5138 (c • h) = c * F.auxDef_5138 h := by
  unfold auxDef_5138
  rw [smul_assoc, aux_eq_lem_2295 hx (Submodule.smul_mem _ h F.aux_mem_lem_688)]

variable (hc : ∀ P : aux_sym_360 k K, M.expDef_55 E P)
include hc

theorem aux_lem_28016 : AuxNs1458 k p M.aux_sym_363 F.auxDef_13458 :=
  ⟨F.fld_2685, fun P => AuxNs5611.AuxNs19.aux_sym_1081 hx (hc P) (F.isRegular P)⟩

theorem aux_eq_lem_7202 (F' : AuxNs6282 M E) {h : K} (hh : h ∈ submoduleDef_147 k M.aux_sym_363 (p + 1)) :
    F.auxDef_5138 h = F'.auxDef_5138 h := by
  have hmem : h • F.auxDef_13458 - h • F'.auxDef_13458 ∈ aux_sym_7833 (aux_sym_10661 k M.aux_sym_363) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • aux_sym_10661 k M.aux_sym_363) P) := exp_iff_lem_10.1 hh P
    have h2 := AuxNs5611.AuxNs19.aux_lem_490 hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • aux_sym_10661 k M.aux_sym_363) P) *
          WithZero.exp (-(p * aux_sym_10661 k M.aux_sym_363 P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold auxDef_5138
  rw [← sub_eq_zero,
    ← aux_eq_lem_643 hx (Submodule.smul_mem _ h F.aux_mem_lem_688) (Submodule.smul_mem _ h F'.aux_mem_lem_688),
    aux_eq_zero_lem_764 hx hmem]

theorem aux_lem_24189 {h : K} (hh : h ∈ submoduleDef_147 k M.aux_sym_363 (p + 1)) {u : A} (hu : auxDef_12956 k (M.red u))
    {ψ : aux_sym_360 k K → M.Lift} (hψ : ∀ P, M.AuxNs19 E P (ψ P)) (hfin : {P | (ψ P).aux_decl_293 u ≠ 0}.Finite) :
    F.auxDef_5138 h =
      sumDef_32 k (M.red u) ((h / aux_sym_1376 k M.aux_sym_363 (M.red u) ^ (p + 1)) • fun P => (ψ P).aux_decl_293 u) := by
  have hu' : aux_sym_1376 k M.aux_sym_363 (M.red u) ≠ 0 := (aux_iff_lem_1412 hx).1 hu
  have hd : aux_sym_1376 k M.aux_sym_363 M.aux_sym_363 = 1 := aux_eq_lem_14274 hx
  obtain ⟨h_step_17852, h_step_11021⟩ := M.aux_eq_zero_lem_1342 hu'
  have key : ∀ P, (ψ P).aux_decl_293 u =
      aux_sym_1376 k M.aux_sym_363 (M.red u) ^ p * ((ψ P).aux_decl_293 M.coord - h_step_17852.aux_decl_293 M.coord) := fun P => by
    have := M.aux_eq_lem_15837 hd h_step_17852 (ψ P) u
    rwa [h_step_11021, sub_zero] at this
  have h_step_30417 : {P : aux_sym_360 k K | ¬P.1 ((ψ P).aux_decl_293 M.coord - h_step_17852.aux_decl_293 M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : AuxNs6282 M E := ⟨ψ, hψ, by
    convert add_mem (aux_mem_lem_2604 h_step_30417) (aux_mem_lem_2040 (h_step_17852.aux_decl_293 M.coord)) using 1
    funext P
    simp⟩
  rw [F.aux_eq_lem_7202 hx hc G hh, aux_eq_lem_14482 hx hu]
  have h_step_55675 : aux_sym_1376 k M.aux_sym_363 (M.red u) • (h / aux_sym_1376 k M.aux_sym_363 (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).aux_decl_293 u) = h • G.auxDef_13458 - fun _ => h * h_step_17852.aux_decl_293 M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, auxDef_13458, G]
    field_simp
    ring
  rw [h_step_55675, aux_eq_lem_643 hx (Submodule.smul_mem _ h G.aux_mem_lem_688) (aux_mem_lem_2040 _), aux_eq_zero_lem_462 hx, sub_zero]
  rfl

end AuxNs6282
end aux_sym_5167.aux_sym_3096

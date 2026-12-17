module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleDefs2
public import Proofs.WittVector.WittSubmoduleRingHom
public import Proofs.Polynomial.PolyRingHomSubringLt
public import Proofs.Valuation.ValuationPolyAlgHomEq
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleMem2

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def AuxNs2342.auxDef_48 (x : AuxNs2342 p A) : A →+* AuxNs2295 p (aux_sym_1256.aux_sym_7932 p) := trunc.comp x

theorem AuxNs2342.aux_eq_lem_15469 (x : AuxNs2342 p A) : wittRingHomCoeffDef.comp x.auxDef_48 = x.aux_sym_269 := by
  ext a
  simp [AuxNs2342.auxDef_48, AuxNs2342.aux_sym_269, WittVector.constantCoeff_apply]

theorem ring_hom_eq_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* AuxNs2295 p (primeDef_94 p A), (∀ a, wittRingHomCoeffDef (g a) = aux_decl_236 p a) ∧
      (∀ a, coeffDef_43 (g a) = auxDef_6998 p a) ∧
      ∀ x : AuxNs2342 p A, (aux_decl_402 (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x)).comp g = x.auxDef_48 := by
  let ev : AuxNs2342 p A → AuxNs2295 p (primeDef_94 p A) →+* AuxNs2295 p (aux_sym_1256.aux_sym_7932 p) :=
    fun x => aux_decl_402 (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x)
  have key : ∀ u v : AuxNs2295 p (primeDef_94 p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine aux_eq_lem_8416 (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg wittRingHomCoeffDef (h x)
    · simpa [ev] using congrArg coeffDef_43 (h x)
  let f : A → AuxNs2295 p (primeDef_94 p A) := fun a => aux_sym_2525 (aux_decl_236 p a) (auxDef_6998 p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    aux_eq_lem_8416 (by simp [ev, f]) (by simp [ev, f, auxDef_6998])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure AuxNs4184 (b : AuxNs1848 s A) (x : AuxNs2342 p A) : Type 1 where
  aux_sym_5632 : aux_decl_720 (b.ringHomDef_94 x.aux_sym_269).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (AuxNs2295 p (aux_sym_1256.aux_sym_7932 p)) B]
  M : AuxNs5611 p (aux_sym_1256.aux_sym_7932 p) aux_sym_5632.K B
  z : B
  aux_sym_1131 : M.aux_sym_363 = aux_sym_5632.ξ
  aux_sym_4429 : M.red z = aux_sym_5632.υ
  fld_1831 : AuxNs38.AuxNs5488 (b.ringHomDef_94 x.auxDef_48).core M z
  family : AuxNs6282 M (AuxNs38.auxDef_2959 (b.ringHomDef_94 x.auxDef_48).core M.coord z)

attribute [instance] AuxNs4184.commRing AuxNs4184.algebra

variable {b : AuxNs1848 s A} {x : AuxNs2342 p A}

private theorem aux_eq_lem_15681 (x : AuxNs2342 p A) :
    AuxNs38.auxDef_5373 (b.ringHomDef_94 x.auxDef_48).core = (b.ringHomDef_94 x.aux_sym_269).core :=
  funext fun l => RingHom.congr_fun x.aux_eq_lem_15469 (b.core l)

theorem AuxNs1848.AuxNs5487.aux_nonempty_lem_34 (hb : b.AuxNs5487) (hp : s.σ.auxDef_1669 < p) (x : AuxNs2342 p A) :
    Nonempty (AuxNs4184 b x) := by
  obtain ⟨C⟩ := (hb.map x.aux_sym_269).core.aux_nonempty_lem_95 (aux_lem_32392 (aux_sym_1256.aux_sym_7932 p) hp)
  have hA : AuxNs38.AuxNs5939 (AuxNs38.auxDef_5373 (b.ringHomDef_94 x.auxDef_48).core) C.ξ C.υ := by
    rw [aux_eq_lem_15681]
    exact C.aux_sym_7173
  obtain ⟨B, _, _, M, z, hbase, h_step_23599, hw⟩ := (hb.map x.auxDef_48).core.aux_eq_lem_14937 hA
  obtain ⟨F⟩ := hw.aux_nonempty_lem_52
  exact ⟨{ aux_sym_5632 := C, B := B, M := M, z := z, aux_sym_1131 := hbase, aux_sym_4429 := h_step_23599, fld_1831 := hw, family := F }⟩

namespace AuxNs4184

variable (C : AuxNs4184 b x)

abbrev aux_sym_4787 (i : auxDef_13761 s.σ.g) : C.aux_sym_5632.K := (b.ringHomDef_94 x.aux_sym_269).auxDef_1122 C.aux_sym_5632 i

def auxDef_4657 (i j : auxDef_13761 s.σ.g) (m : ℕ) : aux_sym_1256.aux_sym_7932 p := C.family.auxDef_5138 (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j)

theorem aux_mem_lem {i j : auxDef_13761 s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.aux_sym_4787 i ^ m * C.aux_sym_4787 j ∈ submoduleDef_147 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ (p + 1) := by
  have hm := prod_mem_lem_32 (k := aux_sym_1256.aux_sym_7932 p) (f := fun _ : Fin m => C.aux_sym_4787 i)
    (fun _ => (b.ringHomDef_94 x.aux_sym_269).aux_mem_lem_2194 C.aux_sym_5632 i) ((b.ringHomDef_94 x.aux_sym_269).aux_mem_lem_2194 C.aux_sym_5632 j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem aux_eq_lem_2902 : AuxNs38.auxDef_5373 (b.ringHomDef_94 x.auxDef_48).core = (b.ringHomDef_94 x.aux_sym_269).core :=
  aux_eq_lem_15681 x

omit C in
theorem aux_eq_lem_3647 : AuxNs38.auxDef_5373 (b.ringHomDef_94 x.auxDef_48).branch = (b.ringHomDef_94 x.aux_sym_269).branch :=
  funext fun l => RingHom.congr_fun x.aux_eq_lem_15469 (b.branch l)

theorem aux_ne_zero_lem_561 (hb : b.AuxNs5487) (i : auxDef_13761 s.σ.g) (w : AuxNs175 s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.auxDef_4657 i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.aux_sym_269
  have hx := C.fld_1831.aux_sym_4098
  have he := (b.ringHomDef_94 x.aux_sym_269).aux_mem_lem_2194 C.aux_sym_5632 i
  have hη := hb'.submodule_le_lem_26 C.aux_sym_5632 w
  rw [← C.aux_sym_1131] at he hη
  exact (C.family.aux_lem_28016 hx C.fld_1831.aux_lem_23916).ne_zero_of_submodule_lem_7 hx
    ((b.ringHomDef_94 x.aux_sym_269).aux_sym_5899 C.aux_sym_5632) hp h he (hb'.aux_ne_zero_lem_1052 C.aux_sym_5632 i) hη

end AuxNs4184

end aux_sym_5167.aux_sym_3096

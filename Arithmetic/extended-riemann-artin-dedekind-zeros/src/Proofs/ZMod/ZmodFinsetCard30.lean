module
public import Proofs.ZMod.ZmodDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

abbrev zmodDef_121 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev zmodDef_42 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev aux_sym_4547 : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev aux_sym_9258 : Type := Fin L.N → L.zmodDef_42 × L.zmodDef_121

def aux_sym_1042 : aux_sym_1797 → L.aux_sym_4547 := fun ω k => L.X k ω

def aux_sym_9729 : aux_sym_1797 → L.aux_sym_9258 := fun ω j => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω)

theorem aux_lem_15813 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : aux_sym_1797 → Γ}
    (h : AuxNs2909 E) (f : Γ →+ Δ) (hf : Function.Surjective f) : AuxNs2909 fun ω => f (E ω) :=
  AuxNs2909.comp h (aux_lem_30302 f hf)

def aux_sym_1947 : L.aux_sym_4547 × L.zmodDef_121 × L.zmodDef_42 × L.aux_sym_9258 →+ L.zmodDef_121 × L.zmodDef_42 × L.aux_sym_9258 := AddMonoidHom.snd _ _

def toC : L.aux_sym_4547 × L.zmodDef_121 × L.zmodDef_42 × L.aux_sym_9258 →+ L.aux_sym_9258 :=
  (AddMonoidHom.snd L.zmodDef_42 L.aux_sym_9258).comp ((AddMonoidHom.snd L.zmodDef_121 (L.zmodDef_42 × L.aux_sym_9258)).comp L.aux_sym_1947)

def toX : L.aux_sym_4547 × L.zmodDef_121 × L.zmodDef_42 × L.aux_sym_9258 →+ L.aux_sym_4547 := AddMonoidHom.fst _ _

theorem aux_lem_5610 : AuxNs2909 (aux_sym_352 L.aux_sym_1042 L.aux_sym_9729) :=
  aux_lem_15813 L.aux_sym_4795 (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem aux_lem_11883 : AuxNs2909 (aux_sym_352 L.aux_sym_1042 L.Z) :=
  aux_lem_15813 L.aux_sym_4795 (L.toX.prod ((AddMonoidHom.fst L.zmodDef_121 (L.zmodDef_42 × L.aux_sym_9258)).comp L.aux_sym_1947))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem aux_lem_19379 {j : ℕ} (hj : j < L.N) : AuxNs2909 (aux_sym_352 (aux_sym_352 L.aux_sym_1042 (L.aux_sym_1100 j)) (L.aux_sym_491 j)) := by
  let toJ : L.aux_sym_4547 × L.zmodDef_121 × L.zmodDef_42 × L.aux_sym_9258 →+ L.zmodDef_42 × L.zmodDef_121 :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.zmodDef_42 × L.zmodDef_121) ⟨j, hj⟩).comp L.toC
  exact aux_lem_15813 L.aux_sym_4795 ((L.toX.prod ((AddMonoidHom.snd L.zmodDef_42 L.zmodDef_121).comp toJ)).prod
    ((AddMonoidHom.fst L.zmodDef_42 L.zmodDef_121).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, aux_sym_1947, toX]⟩)

abbrev aux_sym_251 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev auxDef_6525 : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev AuxNs3418 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.aux_sym_251 : ℤ) ^ k

theorem aux_lem_6570 : (L.aux_sym_251 : ℤ) ^ L.n = (L.auxDef_6525 : ℤ) := by
  simp only [aux_sym_251, auxDef_6525]
  push_cast
  rw [← pow_mul]

theorem aux_eq_lem_1426 : L.AuxNs3418 = L.auxDef_6525 * L.B₀ := by
  simp only [AuxNs3418, auxDef_6525, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.aux_sym_8662
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem aux_eq_lem_2486 : (L.AuxNs3418 : ℤ) = (L.auxDef_6525 : ℤ) * (L.B₀ : ℤ) := by
  rw [L.aux_eq_lem_1426]
  push_cast
  ring

theorem aux_lem_3845 : L.auxDef_6525 ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.fld_437
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def aux_decl_986 (p : ZMod L.auxDef_6525 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.AuxNs3418 :=
  ((p.1.val + L.auxDef_6525 * p.2.val : ℕ) : ZMod L.AuxNs3418)

theorem lt_of_zmod_lem_17 (p : ZMod L.auxDef_6525 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.auxDef_6525 * p.2.val < L.AuxNs3418 := by
  rw [L.aux_eq_lem_1426]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.auxDef_6525 * p.2.val < L.auxDef_6525 + L.auxDef_6525 * p.2.val := by omega
    _ = L.auxDef_6525 * (p.2.val + 1) := by ring
    _ ≤ L.auxDef_6525 * L.B₀ := Nat.mul_le_mul_left _ h2

theorem aux_injective_lem_71 : Function.Injective L.aux_decl_986 := by
  intro p p' h
  have aux_sym_6589 := congrArg ZMod.val h
  simp only [aux_decl_986] at aux_sym_6589
  rw [ZMod.val_natCast_of_lt (L.lt_of_zmod_lem_17 p), ZMod.val_natCast_of_lt (L.lt_of_zmod_lem_17 p')] at aux_sym_6589
  have hpos : 0 < L.auxDef_6525 := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.auxDef_6525) aux_sym_6589
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.auxDef_6525) aux_sym_6589
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def zmodCardDef_4 : ZMod L.auxDef_6525 × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.AuxNs3418 :=
  Equiv.ofBijective L.aux_decl_986 ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.aux_injective_lem_71, by simp [ZMod.card, L.aux_eq_lem_1426, B₀]⟩)

def zmodDef_120 : L.zmodDef_42 →+ ZMod L.auxDef_6525 :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.auxDef_6525)).comp (ZMod.castHom L.aux_lem_3845 (ZMod L.auxDef_6525)).toAddMonoidHom

theorem zmod_eq_lem_75 (r : L.zmodDef_42) : L.zmodDef_120 r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.auxDef_6525) := by
  show (L.ρ : ZMod L.auxDef_6525) * (ZMod.castHom L.aux_lem_3845 (ZMod L.auxDef_6525)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem zmod_lem_25 : IsUnit (L.ρ : ZMod L.auxDef_6525) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.auxDef_6525 = 1 := by simp [auxDef_6525, h]
    haveI : Subsingleton (ZMod     L.auxDef_6525) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.auxDef_6525) =
        1 + (L.aux_sym_251 : ZMod L.auxDef_6525) * ∑ k ∈ Finset.range m, (L.aux_sym_251 : ZMod L.auxDef_6525) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.aux_sym_251 : ZMod L.auxDef_6525) ^ L.n = 0 := by
      have h2 : (L.aux_sym_251 : ℕ) ^ L.n = L.auxDef_6525 := by simp only [aux_sym_251, auxDef_6525, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem aux_surjective_lem_41 : Function.Surjective L.zmodDef_120 := by
  intro y
  obtain ⟨u, hu⟩ := L.zmod_lem_25
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.aux_lem_3845 (ZMod L.auxDef_6525)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.zmodDef_120 r = (L.ρ : ZMod L.auxDef_6525) * ZMod.castHom L.aux_lem_3845 (ZMod L.auxDef_6525) r := rfl
  rw [this, hr, ← hu]
  simp

def aux_sym_7069 (r : L.zmodDef_42) : L.zmodDef_121 := ((L.ρ * (r.val : ℤ) / (L.auxDef_6525 : ℤ) : ℤ) : L.zmodDef_121)

def auxDef_7645 : L.zmodDef_42 × L.zmodDef_121 ≃ L.zmodDef_42 × L.zmodDef_121 where
  toFun p := (p.1, p.2 + L.aux_sym_7069 p.1)
  invFun p := (p.1, p.2 - L.aux_sym_7069 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem zmod_lem_66 (r : L.zmodDef_42) (z : L.zmodDef_121) : L.aux_decl_986 (L.zmodDef_120 r, z + L.aux_sym_7069 r) =
    ((L.ρ * (r.val : ℤ) + (L.aux_sym_251 : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.AuxNs3418) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.zmodDef_120 r).val : ℤ) = x % L.auxDef_6525 := by rw [zmod_eq_lem_75, ZMod.val_intCast]
  have hc : ((L.aux_sym_7069 r).val : ℤ) = x / L.auxDef_6525 % L.B₀ := by
    rw [aux_sym_7069, ZMod.val_intCast]
  have hz : (((z + L.aux_sym_7069 r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.auxDef_6525) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.auxDef_6525 % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.aux_decl_986 (L.zmodDef_120 r, z + L.aux_sym_7069 r) =
      ((((L.zmodDef_120 r).val : ℤ) + (L.auxDef_6525 : ℤ) * (((z + L.aux_sym_7069 r).val : ℕ) : ℤ) : ℤ) : ZMod L.AuxNs3418) := by
    simp [aux_decl_986]
  rw [hr, ha, hz, L.aux_lem_6570, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.auxDef_6525) / L.B₀, ?_⟩
  rw [L.aux_eq_lem_2486]
  have e1 := Int.emod_add_mul_ediv x (L.auxDef_6525 : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.auxDef_6525) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.auxDef_6525 : ℤ) * e2

def aux_sym_7788 : aux_sym_1797 → (Fin L.N → ZMod L.AuxNs3418) :=
  fun ω j => ((L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω : ℤ) : ZMod L.AuxNs3418)

theorem aux_lem_30512 : auxDef_10189 L.aux_sym_7788 L.aux_sym_9729 := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [aux_sym_9729, Prod.mk.injEq] at this
  simp only [aux_sym_7788, aux_sym_1850, this.1, this.2]

theorem aux_lem_10567 (hC : AuxNs2909 L.aux_sym_9729) : AuxNs2909 L.aux_sym_7788 := by
  let aux_sym_6794 := Equiv.piCongrRight fun _ : Fin L.N => L.auxDef_7645
  let h2 : L.aux_sym_9258 →+ (Fin L.N → ZMod L.auxDef_6525 × L.zmodDef_121) :=
    Pi.addMonoidHom fun j => (L.zmodDef_120.prodMap (AddMonoidHom.id L.zmodDef_121)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.zmodDef_42 × L.zmodDef_121) j)
  have aux_sym_4074 : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.aux_surjective_lem_41 (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.zmodDef_120 (L.aux_surjective_lem_41 (d j).1).choose, (d j).2) = d j
    rw [(L.aux_surjective_lem_41 (d j).1).choose_spec]
  let h_step_43073 := Equiv.piCongrRight fun _ : Fin L.N => L.zmodCardDef_4
  have h1 := aux_sym_1069.aux_lem_17925 hC aux_sym_6794
  have h3 := aux_sym_1069.aux_lem_17925 (AuxNs2909.comp h1 (aux_lem_30302 h2 aux_sym_4074)) h_step_43073
  convert h3 using 1
  funext ω j
  change _ = L.aux_decl_986 (L.zmodDef_120 (L.aux_sym_491 j ω), L.aux_sym_1100 j ω + L.aux_sym_7069 (L.aux_sym_491 j ω))
  rw [L.zmod_lem_66]
  rfl

def aux_sym_4462 (x : L.aux_sym_4547) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def aux_sym_3093 (j : ℕ) : aux_sym_1797 → ZMod L.AuxNs3418 :=
  fun ω => ((L.aux_sym_4462 (L.aux_sym_1042 ω) + L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω : ℤ) : ZMod L.AuxNs3418)

theorem aux_lem_26573 : AuxNs2909 (fun ω (j : Fin L.N) => L.aux_sym_3093 j ω) := by
  obtain ⟨-, hC, hi⟩ := aux_sym_3104.mp L.aux_lem_5610
  have hT := L.aux_lem_10567 hC
  have h_step_53039 : Indep L.aux_sym_7788 L.aux_sym_1042 := hi.symm.mono L.aux_lem_30512 fun _ _ h => h
  have := (Indep.aux_sym_4519 hT h_step_53039 fun x => Equiv.addLeft fun _ : Fin L.N => ((L.aux_sym_4462 x : ℤ) : ZMod L.AuxNs3418)).1
  convert this using 1
  funext ω j
  simp only [aux_sym_3093, aux_sym_7788, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end AuxNs1641
end aux_sym_9833

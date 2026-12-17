module
public import Proofs.Submodule.SubmodulePrimeFilter
public import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256 aux_sym_3844
variable {p m : ℕ} [Fact p.Prime] {Ω M : aux_sym_3844.{0} (aux_sym_7932 p)} (φ : Ω.toAuxStruct26.Hom M.toAuxStruct26)
  (h : ∀ A : Ω.Sub Unit, aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_6360 A)

theorem aux_eq_lem_2615 (x : Ω.F) : aux_sym_2804 (aux_decl_926 φ h x) = aux_sym_2804 x := by
  rw [aux_sym_2804, ← aux_sym_3844.aux_eq_zero_lem_1355 φ h, (aux_lem_16599 φ h).dist_eq, aux_sym_2804]

theorem aux_iff_lem_101 {x : Ω.F} : AuxNs285 (aux_decl_926 φ h x) ↔ AuxNs285 x := by
  rw [AuxNs285, AuxNs285, aux_sym_3844.aux_eq_lem_3425, aux_eq_lem_2615]

theorem Cone.aux_decl_926 {gen : Set Ω.F} {aux_sym_10436 : Set M.F} (e : ∀ y ∈ gen, aux_decl_926 φ h y ∈ aux_sym_10436) {y : Ω.F} (hy : Cone gen y) :
    Cone aux_sym_10436 (aux_decl_926 φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [aux_sym_3844.aux_eq_zero_lem_1355]; exact .zero
  | box _ _ a b => rw [aux_sym_3844.aux_sym_1736]; exact .box a b
  | smul c _ a => rw [aux_sym_3844.aux_sym_10195]; exact .smul c a

theorem aux_eq_lem_7002 (a b c : Ω.F) :
    (fun v => aux_decl_926 φ h (aux_sym_8347 a b c v)) = aux_sym_8347 (aux_decl_926 φ h a) (aux_decl_926 φ h b) (aux_decl_926 φ h c) := by
  funext v
  simp only [aux_sym_8347, apply_ite (aux_decl_926 φ h)]

theorem eq_of_finset_lem_262 {N : Finset (OnePoint (aux_sym_7932 p))} {z z' : OnePoint (aux_sym_7932 p) → Ω.F}
    (e : aux_sym_48 p N (fun v => aux_decl_926 φ h (z v)) = aux_sym_48 p N fun v => aux_decl_926 φ h (z' v)) : aux_sym_48 p N z = aux_sym_48 p N z' :=
  aux_sym_10033.AuxNs4528.aux_eq_lem_763 _ _ fun s => (aux_lem_16599 φ h).injective <| by
    rw [aux_eq_lem_14502, aux_eq_lem_14502, ← aux_eq_lem_12801, ← aux_eq_lem_12801, ← aux_eq_lem_14502, ← aux_eq_lem_14502, e]

omit [Fact p.Prime] in
theorem submodule_lem_18 {s : Set (aux_sym_7019 p m)} (hs : s.Finite) : AuxNs3625 (Submodule.span _ s : aux_sym_10453 p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem of_zmod_lem_70 (g : aux_sym_2902 p m) (s : ZMod (p ^ (m + 1))) : AuxNs3625 (submoduleZmodDef g s) := submodule_lem_18 (Set.toFinite _)

variable {κ : ℝ} {h_step_10285 : aux_sym_10453 p m → Ω.F} {ζ : aux_sym_10453 p m → M.F} (e : ∀ N, AuxNs3625 N → aux_decl_926 φ h (h_step_10285 N) = ζ N)
include e

theorem AuxStruct90.pull (mass : Ω.aux_sym_127 = M.aux_sym_127) (z : AuxStruct90 m κ ζ) : AuxStruct90 m κ h_step_10285 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (aux_lem_16599 φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, aux_sym_3844.aux_eq_zero_lem_1355])
  top := (aux_lem_16599 φ h).injective (by rw [e _ (.inr aux_lem_18115), z.top, aux_sym_3844.aux_eq_zero_lem_1355])
  mod N N' a b := (aux_lem_16599 φ h).injective <| by
    rw [aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_1736, e _ a, e _ b, e _ (a.aux_decl_213 b), e _ (a.aux_decl_208 b), z.mod N N' a b]
  fld_1128 N N' a b := by rw [← aux_sym_3844.aux_eq_lem_5471 φ h, e _ (.inl a), e _ (.inl b), z.fld_1128 N N' a b]
  aux_sym_1507 N N' a b := by rw [← aux_sym_3844.aux_eq_lem_5471 φ h, e _ (.inl a), e _ (.inr b), z.aux_sym_1507 N N' a b]
  aux_sym_9702 N N' a b := by rw [← aux_sym_3844.aux_eq_lem_5471 φ h, e _ (.inr a), e _ (.inr b), z.aux_sym_9702 N N' a b]

theorem aux_lem_31419 (g : aux_sym_2902 p m) {y : Ω.F} (hy : Cone (h_step_10285 '' {N | AuxStruct11 g N}) y) :
    Cone (ζ '' {N | AuxStruct11 g N}) (aux_decl_926 φ h y) :=
  hy.aux_decl_926 φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.aux_sym_2611).symm⟩)

theorem AuxNs5396.pull (mass : Ω.aux_sym_127 = M.aux_sym_127) (z : AuxNs5396 m κ ζ) : AuxNs5396 m κ h_step_10285 where
  toAuxStruct90 := z.toAuxStruct90.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← aux_sym_3844.aux_eq_lem_5471 φ h, ← aux_sym_3844.aux_eq_lem_5471 φ h w x, ← aux_sym_3844.aux_eq_lem_5471 φ h w y, aux_sym_3844.aux_sym_1736]
        exact (z.flat g).add _ (aux_lem_31419 φ h e g hx) _ (aux_lem_31419 φ h e g hy) _ (aux_lem_31419 φ h e g hw) }
  normal g y hy := (aux_iff_lem_101 φ h).1 (z.normal g _ (aux_lem_31419 φ h e g hy))
  base g := by
    refine eq_of_finset_lem_262 φ h ?_
    rw [aux_eq_lem_7002, aux_eq_lem_7002, e _ (of_zmod_lem_70 g 0), e _ (of_zmod_lem_70 g 1), e _ (submodule_lem_18 (Set.finite_singleton _)),
      e _ (submodule_lem_18 (Set.finite_singleton _)), e _ (submodule_lem_18 (Set.finite_singleton _))]
    exact z.base g
  zmod_fld_7 g s := by
    refine (aux_lem_16599 φ h).injective ?_
    rw [← aux_eq_lem_12801, aux_eq_lem_7002, aux_sym_3844.aux_sym_1736, e _ (of_zmod_lem_70 g _), e _ (of_zmod_lem_70 g _),
      e _ (submodule_lem_18 (Set.finite_singleton _)), e _ (submodule_lem_18 (Set.finite_singleton _)),
      e _ (submodule_lem_18 (Set.toFinite _))]
    exact z.zmod_fld_7 g s

end aux_sym_4249.AuxNs4096

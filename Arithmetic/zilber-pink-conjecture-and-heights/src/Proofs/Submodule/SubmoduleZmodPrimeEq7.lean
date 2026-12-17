module
public import Proofs.Submodule.SubmoduleZmodPrime7
public import Proofs.Measure.MeasureFilterEnnrealEq10

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256 aux_sym_3844
variable {p m : ℕ} [Fact p.Prime] {Ω M : aux_sym_3844.{0} (aux_sym_7932 p)} (φ : Ω.toAuxStruct26.Hom M.toAuxStruct26)
  (h : ∀ A : Ω.Sub Unit, aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_6360 A)

theorem aux_eq_lem_2615 (x : Ω.F) : aux_sym_2804 (aux_decl_926 φ h x) = aux_sym_2804 x := by
  rw [aux_sym_2804, aux_sym_2804, ← (aux_lem_16599 φ h).dist_eq x 0, aux_sym_3844.aux_eq_zero_lem_1355]

theorem aux_iff_lem_101 {x : Ω.F} : AuxNs285 (aux_decl_926 φ h x) ↔ AuxNs285 x := by
  rw [AuxNs285, AuxNs285, aux_sym_3844.aux_eq_lem_3425, aux_eq_lem_2615]

theorem Cone.aux_decl_926 {gen : Set Ω.F} {aux_sym_10436 : Set M.F} (e : ∀ y ∈ gen, aux_decl_926 φ h y ∈ aux_sym_10436)
    {y : Ω.F} (hy : Cone gen y) : Cone aux_sym_10436 (aux_decl_926 φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact aux_sym_3844.aux_eq_zero_lem_1355 φ h ▸ .zero
  | box _ _ ih ih' => exact aux_sym_3844.aux_sym_1736 φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact aux_sym_3844.aux_sym_10195 φ h c _ ▸ .smul c ih

theorem aux_eq_lem_7002 (a b c : Ω.F) :
    (fun v => aux_decl_926 φ h (aux_sym_8347 a b c v)) = aux_sym_8347 (aux_decl_926 φ h a) (aux_decl_926 φ h b) (aux_decl_926 φ h c) := by
  ext1 v; unfold aux_sym_8347; split_ifs <;> rfl

theorem eq_of_finset_lem_262 {N : Finset (OnePoint (aux_sym_7932 p))} {z z' : OnePoint (aux_sym_7932 p) → Ω.F}
    (e : aux_sym_48 p N (fun v => aux_decl_926 φ h (z v)) = aux_sym_48 p N fun v => aux_decl_926 φ h (z' v)) :
    aux_sym_48 p N z = aux_sym_48 p N z' := by
  refine aux_sym_10033.AuxNs4528.aux_eq_lem_763 _ _ fun s => (aux_lem_16599 φ h).injective ?_
  simpa only [aux_eq_lem_14502, aux_eq_lem_12801] using congrArg (aux_sym_10033.AuxNs4528.aux_sym_347 · s) e

omit [Fact p.Prime] in
theorem submodule_lem_18 {s : Set (aux_sym_7019 p m)} (hs : s.Finite) : AuxNs3625 (Submodule.span _ s : aux_sym_10453 p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem of_zmod_lem_70 (g : aux_sym_2902 p m) (s : ZMod (p ^ (m + 1))) : AuxNs3625 (submoduleZmodDef g s) :=
  submodule_lem_18 ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {h_step_10285 : aux_sym_10453 p m → Ω.F} {ζ : aux_sym_10453 p m → M.F}
  (e : ∀ N, AuxNs3625 N → aux_decl_926 φ h (h_step_10285 N) = ζ N)
include e

private theorem aux_eq_lem_641 {N : aux_sym_10453 p m} (hN : AuxNs3625 N) {y : Ω.F} (hy : ζ N = aux_decl_926 φ h y) :
    h_step_10285 N = y :=
  (aux_lem_16599 φ h).injective ((e N hN).trans hy)

private theorem aux_eq_lem_11554 {N N' : aux_sym_10453 p m} (hN : AuxNs3625 N) (hN' : AuxNs3625 N') :
    aux_sym_6129 (h_step_10285 N) (h_step_10285 N') = aux_sym_6129 (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', aux_sym_3844.aux_eq_lem_15852]

private theorem submodule_eq_lem_39 (s : Set (aux_sym_7019 p m)) [Finite s] :
    aux_decl_926 φ h (h_step_10285 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (submodule_lem_18 (Set.toFinite s))

theorem AuxStruct90.pull (mass : Ω.aux_sym_127 = M.aux_sym_127) (z : AuxStruct90 m κ ζ) : AuxStruct90 m κ h_step_10285 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := aux_eq_lem_641 φ h e (.inl Submodule.fg_bot) (z.bot.trans (aux_sym_3844.aux_eq_zero_lem_1355 φ h).symm)
  top := aux_eq_lem_641 φ h e (.inr aux_lem_18115) (z.top.trans (aux_sym_3844.aux_eq_zero_lem_1355 φ h).symm)
  mod N N' hN hN' := (aux_lem_16599 φ h).injective <| by
    rw [aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_1736, e N hN, e N' hN', e _ (hN.aux_decl_213 hN'), e _ (hN.aux_decl_208 hN')]
    exact z.mod N N' hN hN'
  fld_1128 N N' hN hN' := (aux_eq_lem_11554 φ h e (.inl hN) (.inl hN')).trans (z.fld_1128 N N' hN hN')
  aux_sym_1507 N C hN hC := (aux_eq_lem_11554 φ h e (.inl hN) (.inr hC)).trans (z.aux_sym_1507 N C hN hC)
  aux_sym_9702 C C' hC hC' := (aux_eq_lem_11554 φ h e (.inr hC) (.inr hC')).trans (z.aux_sym_9702 C C' hC hC')

theorem aux_lem_31419 (g : aux_sym_2902 p m) {y : Ω.F} (hy : Cone (h_step_10285 '' {N | AuxStruct11 g N}) y) :
    Cone (ζ '' {N | AuxStruct11 g N}) (aux_decl_926 φ h y) := by
  refine Cone.aux_decl_926 φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.aux_sym_2611).symm⟩

theorem AuxNs5396.pull (mass : Ω.aux_sym_127 = M.aux_sym_127) (z : AuxNs5396 m κ ζ) : AuxNs5396 m κ h_step_10285 where
  toAuxStruct90 := AuxStruct90.pull φ h e mass z.toAuxStruct90
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_eq_lem_15852] using (z.flat g).add _
          (aux_lem_31419 φ h e g hx) _ (aux_lem_31419 φ h e g hy) _ (aux_lem_31419 φ h e g hw) }
  normal g y hy := (aux_iff_lem_101 φ h).1 (z.normal g _ (aux_lem_31419 φ h e g hy))
  base g := eq_of_finset_lem_262 φ h <| by
    simpa only [aux_eq_lem_7002, submoduleZmodDef, submodule_eq_lem_39 φ h e] using z.base g
  zmod_fld_7 g s := (aux_lem_16599 φ h).injective <| by
    simpa only [← aux_eq_lem_12801, aux_eq_lem_7002, aux_sym_3844.aux_sym_1736, submoduleZmodDef, submodule_eq_lem_39 φ h e] using
      z.zmod_fld_7 g s

end aux_sym_4249.AuxNs4096

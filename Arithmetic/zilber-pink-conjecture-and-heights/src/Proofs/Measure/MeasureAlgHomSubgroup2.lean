module

public import Proofs.Measure.MeasureIntegrablePoly4
public import Proofs.General.AuxLemmas1432
public import Proofs.General.NnrealEq10

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256

section Lattice
variable {L : Type*} [aux_sym_7861 L]

def aux_sym_7087 (x y : aux_sym_6440 L) (c : ℝ) : Prop :=
  (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def AuxNs723 (L : Type*) [aux_sym_7861 L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (AuxNs723 L) (aux_sym_6440 L) where
  smul e x := aux_sym_6440.aux_decl_211 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem AuxNs723.aux_sym_10291 (e : AuxNs723 L) (x : aux_sym_6440 L) (a : ℝ) : (e • x).step a = e.1 (x.step a) :=
  rfl
theorem AuxNs723.aux_sym_7451 (e : AuxNs723 L) (x y : aux_sym_6440 L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  aux_sym_6440.aux_eq_lem_7921 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem AuxNs723.aux_sym_3973 (e : AuxNs723 L) (x y : aux_sym_6440 L) : aux_sym_6129 (e • x) (e • y) = aux_sym_6129 x y :=
  aux_sym_6440.aux_eq_lem_433 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem AuxNs723.aux_eq_lem_9618 (e : AuxNs723 L) (S : L) : e • aux_sym_6440.aux_sym_294 S = aux_sym_6440.aux_sym_294 (e.1 S) :=
  aux_sym_6440.aux_eq_lem_1166 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem AuxNs723.aux_sym_10934 (e : AuxNs723 L) {x x' y : aux_sym_6440 L} (h : aux_sym_6440.AuxNs5301 x x' y) :
    aux_sym_6440.AuxNs5301 (e • x) (e • x') (e • y) := fun a => by
  unfold aux_sym_6440.AuxNs6352
  rw [AuxNs723.aux_sym_10291, ← AuxNs723.aux_eq_lem_9618, AuxNs723.aux_sym_3973, AuxNs723.aux_sym_3973]
  exact h a

theorem le_of_i_sup_lem_4 {f : L → L} (mono : Monotone f)
    (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : aux_sym_6440 L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [aux_sym_6440.aux_lem_27740, aux_sym_6440.aux_lem_27740]
  refine le_iInf₂ fun b hb => ?_
  have hb' : b + (c + c') ∈ Set.Iio a := by simp only [Set.mem_Iio] at hb ⊢; linarith
  refine (mono (iInf₂_le _ hb')).trans ((sup _).trans_le (iSup_le fun s => ?_))
  refine (mono.map_inf_le _ _).trans (le_iSup_of_le (s - c) (inf_le_inf (h s) ((h' _).trans_eq ?_)))
  congr 1; ring

namespace aux_sym_7087
variable {x y z x' y' : aux_sym_6440 L} {c c' : ℝ}
theorem aux_sym_169 (x : aux_sym_6440 L) (hc : 0 ≤ c) : aux_sym_7087 x x c :=
  ⟨fun a => x.anti (sub_le_self a hc), fun a => x.anti (sub_le_self a hc)⟩
theorem symm (h : aux_sym_7087 x y c) : aux_sym_7087 y x c := And.symm h
theorem trans (h : aux_sym_7087 x y c) (h' : aux_sym_7087 y z c') : aux_sym_7087 x z (c + c') :=
  ⟨fun a => by simpa only [sub_sub] using (h.1 a).trans (h'.1 _),
    fun a => by simpa only [sub_sub, add_comm c] using (h'.2 a).trans (h.2 _)⟩
theorem mono (h : aux_sym_7087 x y c) (hc : c ≤ c') : aux_sym_7087 x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (by linarith)), fun a => (h.2 a).trans (x.anti (by linarith))⟩
theorem smul (e : AuxNs723 L) (h : aux_sym_7087 x y c) : aux_sym_7087 (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : aux_sym_7087 x y c) (h' : aux_sym_7087 x' y' c') : aux_sym_7087 (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨le_of_i_sup_lem_4 (f := id) monotone_id (fun _ => rfl) h.1 h'.1,
    le_of_i_sup_lem_4 (f := id) monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem aux_lem_114 {z' : aux_sym_6440 L} (hz : aux_sym_6440.aux_sym_9799 z z') (hx : aux_sym_6440.AuxNs5301 z z' x) (hy : aux_sym_6440.AuxNs5301 z z' y)
    (h : aux_sym_7087 (x ⊞₂ z) (y ⊞₂ z) c) : aux_sym_7087 x y c := by
  have := h.box (aux_sym_169 z' le_rfl)
  rwa [hz.aux_eq_lem_8972 hx, hz.aux_eq_lem_8972 hy, add_zero] at this
end aux_sym_7087

def AuxNs2139 (p : ℕ) {ι : Type} (x y : ℕ → ι → aux_sym_6440 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, aux_sym_7087 (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace AuxNs2139
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → aux_sym_6440 L}
theorem aux_sym_169 (x : ℕ → ι → aux_sym_6440 L) : AuxNs2139 p x x :=
  ⟨0, .of_forall fun D i => aux_sym_7087.aux_sym_169 _ (zero_div _).ge⟩
theorem aux_lem_439 (h : ∀ D i, x D i = y D i) : AuxNs2139 p x y :=
  ⟨0, .of_forall fun D i => by rw [h D i]; exact aux_sym_7087.aux_sym_169 _ (zero_div _).ge⟩
theorem symm (h : AuxNs2139 p x y) : AuxNs2139 p y x :=
  h.imp fun _ hc => hc.mono fun _ h i => (h i).symm
theorem trans (h : AuxNs2139 p x y) (h' : AuxNs2139 p y z) : AuxNs2139 p x z :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).trans (h.2 i)⟩
theorem smul (e : ℕ → ι → AuxNs723 L) (h : AuxNs2139 p x y) :
    AuxNs2139 p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D h i => (h i).smul (e D i)
theorem box (h : AuxNs2139 p x y) (h' : AuxNs2139 p x' y') :
    AuxNs2139 p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).box (h.2 i)⟩
theorem comp (h : AuxNs2139 p x y) (f : ℕ → ι' → ι) :
    AuxNs2139 p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D h i => h (f D i)
theorem aux_lem_31278 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, AuxNs2139 p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : AuxNs2139 p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D h i =>
    (h (f i) ⟨i, rfl⟩).mono (by gcongr; exact hC ⟨f i, rfl⟩)⟩
theorem aux_lem_114 {z z' : aux_sym_6440 L} (hz : aux_sym_6440.aux_sym_9799 z z') (hx : ∀ D i, aux_sym_6440.AuxNs5301 z z' (x D i))
    (hy : ∀ D i, aux_sym_6440.AuxNs5301 z z' (y D i))
    (h : AuxNs2139 p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : AuxNs2139 p x y :=
  h.imp fun _ hc => hc.mono fun D h i => aux_sym_7087.aux_lem_114 hz (hx D i) (hy D i) (h i)
end AuxNs2139
end Lattice

variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K}

abbrev aux_sym_340 (M : aux_sym_3844.{0} K) := M.toAuxStruct26.subalgebraDef_25

def AuxNs4561 (φ : aux_sym_340 M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).linearMapDef_4 φ ≤ y.step (a - c)

def auxDef_4375 : (aux_sym_340 M)ˣ →* AuxNs723 (M.Sub Unit) where
  toFun u := ⟨{ toFun := AuxStruct26.Sub.linearMapDef_4 u.1, invFun := AuxStruct26.Sub.linearMapDef_4 u⁻¹.1
                left_inv := AuxStruct26.Sub.aux_eq_lem_8641 u, right_inv := AuxStruct26.Sub.aux_eq_lem_7052 u
                map_rel_iff' := fun {a b} => ⟨fun h => (AuxStruct26.Sub.aux_eq_lem_8641 u a).ge.trans
                  ((AuxStruct26.Sub.aux_le_lem_3456 u⁻¹.1 h).trans (AuxStruct26.Sub.aux_eq_lem_8641 u b).le),
                  AuxStruct26.Sub.aux_le_lem_3456 _⟩ },
    aux_eq_lem_3998 u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext AuxStruct26.Sub.aux_eq_lem_13938))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (AuxStruct26.Sub.aux_eq_lem_2636 u.1 v.1)))
theorem aux_eq_lem_12919 (u : (aux_sym_340 M)ˣ) (x : M.F) (a : ℝ) :
    (auxDef_4375 u • x).step a = (x.step a).linearMapDef_4 u.1 := rfl

section AuxStruct247
variable {G : Type} [Group G] (b : aux_sym_3844.AuxStruct247 G M)
theorem aux_eq_lem_1830 (g : G) (S : M.Sub Unit) :
    (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def auxDef_12723 : G →* AuxNs723 (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := aux_eq_lem_1830 b g,
                right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.aux_lem_29522 g).aux_sym_85 }, b.aux_sym_6360 g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end AuxStruct247

def algHomDef_149 (Φ : M.toAuxStruct26.Hom M'.toAuxStruct26) : aux_sym_340 M →ₐ[K] aux_sym_340 M' := Φ.alg_hom_eq_lem_156.choose
theorem aux_eq_lem_2844 (Φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (φ : aux_sym_340 M) (S : M.Sub Unit) :
    Φ.app Unit (S.linearMapDef_4 φ) = (Φ.app Unit S).linearMapDef_4 (algHomDef_149 Φ φ) :=
  Φ.alg_hom_eq_lem_156.choose_spec.2.1 φ Unit S
abbrev aux_sym_2222 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (x : M.F) : M'.F :=
  aux_sym_3844.aux_decl_926 Φ (h Unit) x
theorem aux_eq_lem_7943 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (x : M.F) (a : ℝ) :
    (aux_sym_2222 h x).step a = Φ.app Unit (x.step a) := rfl
theorem aux_eq_lem_3124 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (u : (aux_sym_340 M)ˣ) (x : M.F) :
    aux_sym_2222 h (auxDef_4375 u • x) = auxDef_4375 (Units.map (algHomDef_149 Φ).toMonoidHom u) • aux_sym_2222 h x :=
  aux_sym_6440.ext (funext fun a => aux_eq_lem_2844 Φ u.1 (x.step a))
theorem aux_iff_lem_240 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) {x y : M.F} {c : ℝ} :
    aux_sym_7087 (aux_sym_2222 h x) (aux_sym_2222 h y) c ↔ aux_sym_7087 x y c := by
  simp only [aux_sym_7087, aux_eq_lem_7943, h.aux_sym_85]
theorem aux_iff_lem_553 {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) {φ : aux_sym_340 M} {x y : M.F}
    {c : ℝ} : AuxNs4561 (algHomDef_149 Φ φ) (aux_sym_2222 h x) (aux_sym_2222 h y) c ↔ AuxNs4561 φ x y c := by
  simp only [AuxNs4561, aux_eq_lem_7943, ← aux_eq_lem_2844, h.aux_sym_85]
theorem aux_eq_lem_10919 {G : Type} [Group G] (b : aux_sym_3844.AuxStruct247 G M) (g : G) (u : (aux_sym_340 M)ˣ) :
    auxDef_12723 b g * auxDef_4375 u = auxDef_4375 (Units.map (algHomDef_149 (b.hom g)).toMonoidHom u) * auxDef_12723 b g :=
  Subtype.ext (OrderIso.ext (funext fun S => aux_eq_lem_2844 (b.hom g) u.1 S))

namespace AuxNs4561
variable {φ ψ : aux_sym_340 M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : AuxNs4561 φ x y c) (hc : c ≤ c') : AuxNs4561 φ x y c' :=
  fun a => (h a).trans (y.anti (by linarith))
theorem aux_lem_16479 (h : ∀ a, Stab φ (x.step a)) : AuxNs4561 φ x x 0 := fun a => by
  rw [sub_zero]; exact h a
theorem mul (h : AuxNs4561 φ y z c) (h' : AuxNs4561 ψ x y c') : AuxNs4561 (φ * ψ) x z (c + c') := fun a => by
  rw [AuxStruct26.Sub.aux_eq_lem_2636, show a - (c + c') = a - c' - c by ring]
  exact (AuxStruct26.Sub.aux_le_lem_3456 φ (h' a)).trans (h _)
theorem aux_sym_256 : AuxNs4561 0 x y c := fun _ => (AuxStruct26.Sub.aux_sym_7480 _).trans_le bot_le
theorem add (h : AuxNs4561 φ x y c) (h' : AuxNs4561 ψ x y c) : AuxNs4561 (φ + ψ) x y c :=
  fun a => (AuxStruct26.Sub.aux_le_lem_6401 φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : AuxNs4561 φ x y c) : AuxNs4561 (a • φ) x y c :=
  fun t => (AuxStruct26.Sub.aux_le_lem_2718 a φ _).trans (h t)
theorem box (h : AuxNs4561 φ x y c) (h' : AuxNs4561 φ x' y' c') :
    AuxNs4561 φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  le_of_i_sup_lem_4 (f := fun S => AuxStruct26.Sub.linearMapDef_4 φ S) (fun _ _ => AuxStruct26.Sub.aux_le_lem_3456 φ)
    (fun A => aux_sym_3844.i_sup_eq_lem_75 φ A) h h'
theorem aux_lem_15215 (h : AuxNs4561 φ y z c) (h' : aux_sym_7087 x y c') : AuxNs4561 φ x z (c + c') := fun a => by
  rw [show a - (c + c') = a - c' - c by ring]
  exact (AuxStruct26.Sub.aux_le_lem_3456 φ (h'.1 a)).trans (h _)
theorem aux_lem_13709 (h : AuxNs4561 φ x y c) (h' : aux_sym_7087 y z c') : AuxNs4561 φ x z (c + c') := fun a => by
  rw [← sub_sub]; exact (h a).trans (h'.1 _)
theorem conj (h : AuxNs4561 φ x y c) {u : (aux_sym_340 M)ˣ} (hu : Commute φ u.1) :
    AuxNs4561 φ (auxDef_4375 u • x) (auxDef_4375 u • y) c := fun a => by
  rw [aux_eq_lem_12919, aux_eq_lem_12919, ← AuxStruct26.Sub.aux_eq_lem_2636, hu.eq, AuxStruct26.Sub.aux_eq_lem_2636]
  exact AuxStruct26.Sub.aux_le_lem_3456 _ (h a)
theorem aux_lem_114 {z' : M.F} (hz : aux_sym_6440.aux_sym_9799 z z') (hx : aux_sym_6440.AuxNs5301 z z' x) (hy : aux_sym_6440.AuxNs5301 z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : AuxNs4561 φ (x ⊞₂ z) (y ⊞₂ z) c) : AuxNs4561 φ x y c := by
  have := h.box (aux_lem_16479 hφ)
  rwa [hz.aux_eq_lem_8972 hx, hz.aux_eq_lem_8972 hy, add_zero] at this
end AuxNs4561
theorem aux_iff_lem_300 {u : (aux_sym_340 M)ˣ} {x y : M.F} {c : ℝ} :
    aux_sym_7087 (auxDef_4375 u • x) y c ↔ AuxNs4561 u.1 x y c ∧ AuxNs4561 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => ((auxDef_4375 u).1.symm_apply_le).symm)

end aux_sym_4249.AuxNs4096

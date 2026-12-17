module

public import Proofs.Measure.MeasureZmodPrime59

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.RingHomZmodNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686}

def aux_decl_1011 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → AuxStruct302 w Γ) : AuxStruct302 w Γ :=
  (Finset.univ.toList.map F).foldr add aux_sym_256

private theorem aux_lem_5656 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : AuxNs234 f) (g : Δ ≃ Δ') : AuxNs234 (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem aux_lem_28237 {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : AuxNs234 f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem aux_lem_12811 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    AuxNs234 (proj (Q := Q) α) := by
  show AuxNs234 (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine aux_lem_28237 _ fun c => ⟨Pi.single α c, by simp⟩

def zmodDef_76 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.aux_sym_4055 a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.auxDef_2378 a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem aux_lem_18844 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) (π : Pl) : AuxNs234 (zmodDef_76 e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.aux_sym_4055 a Q (e.lo π) = Q (e.lo π) / a := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.lo]
  have aux_sym_10764 : e.aux_sym_4055 a Q (e.up π) = a * Q (e.up π) := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]
  have aux_sym_8036 : e.lo π ≠ e.up π := by simp [aux_sym_6449.up, aux_sym_6449.lo]
  have hdvd : a ∣ e.aux_sym_4055 a Q (e.up π) := aux_sym_10764 ▸ dvd_mul_right a _
  let h : Box (e.aux_sym_4055 a Q) →+ ZMod (e.aux_sym_4055 a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.aux_sym_4055 a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.aux_sym_4055 a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.aux_sym_4055 a Q (e.up π))), ?_⟩
    simp [h, aux_sym_8036, aux_sym_8036.symm]
  let aux_sym_6713 : ZMod (e.aux_sym_4055 a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective aux_sym_6713 := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu aux_sym_6589
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [aux_sym_6713, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.aux_sym_4055 a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective aux_sym_6713 := (Fintype.bijective_iff_injective_and_card aux_sym_6713).2 ⟨hinj, hcard⟩
  have h_step_55675 : zmodDef_76 e (Q := Q) a π = Equiv.ofBijective aux_sym_6713 hbij ∘ h := by
    funext X
    simp only [zmodDef_76, aux_sym_6449.auxDef_2378, Function.comp_apply, Equiv.ofBijective_apply, aux_sym_6713, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h_step_55675]
  exact aux_lem_5656 (aux_lem_28237 h hs) _

def aux_sym_7421 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) (J' : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α)))
    (h_step_42737 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π)))) : AuxStruct302 w (Box (e.aux_sym_4055 a Q)) :=
  add (aux_decl_1011 fun π => add (aux_sym_254 (proj (e.up π)) (aux_lem_12811 _) (J' (e.up π)))
      (aux_sym_254 (zmodDef_76 e a π) (aux_lem_18844 e ha π) (h_step_42737 π)))
    (aux_decl_1011 fun i => aux_sym_254 (proj (e (Sum.inr i))) (aux_lem_12811 _) (J' (e (Sum.inr i))))

open Classical in
def zmodDistNnrealDef_9 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU aux_sym_829 X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.AuxNs6603 (1 / 8) (fun P =>
    ∀ E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (aux_sym_352 E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P)) → ((a : ℕ) : aux_sym_7243 P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : aux_sym_7243 P) ≠ 0) →
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
          t • (w.aux_decl_194 P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.aux_decl_194 P sc.n aux_sym_829 E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • aux_sym_10283 (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
            ((((wi : ℤ) : aux_sym_7243 P) + ((a : ℕ) : aux_sym_7243 P)⁻¹ : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
          (w.aux_decl_194 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.aux_decl_194 P sc.n Y E₂) ≤ δ₀)

end aux_sym_10207.aux_sym_5838.RingHomZmodNs

module

public import Proofs.Matrix.MatrixTendstoEventually11
import Proofs.Matrix.MatrixFinset10
import Proofs.Finset.FinsetMod31

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2201
open AuxNs5798

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset auxDef_9505} {E : ι → Finset ℝ}

variable (U I E) in
structure AuxNs950 : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace AuxNs950
variable (ex : AuxNs950 U I E)
include ex

theorem aux_sym_8746 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs423) : ∀ᶠ a in (U : Filter ι), aux_sym_141 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := aux_exists_lem_337 hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, AuxNs2836.aux_lem_14577 hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs423) :
    ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.aux_sym_8746 (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : AuxNs4763 g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using AuxNs2836.aux_lem_29551 hI ha

end AuxNs950

def AuxNs3481 (I : Finset auxDef_9505) (E : Finset ℝ) (f J : auxDef_6965 auxDef_9505) (ℓ : ℕ) : Prop :=
  AuxStruct60 I E f J ℓ ∧ auxDef_8683 I E f ∧ sumDef_174 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : auxDef_6965 auxDef_9505} {ℓ : ℕ}

namespace AuxNs3481
variable {I : Finset auxDef_9505} {E : Finset ℝ} {f : auxDef_6965 auxDef_9505} (h : AuxNs3481 I E f J ℓ) {s : aux_sym_10109 auxDef_9505 ρ κ}
  (hs : s.AuxNs91 (aux_sym_141 I E))
include h hs

theorem aux_lem_504 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, aux_sym_141 I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine AuxNs5559.le h.1.mono (aux_lem_4578 hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [aux_sym_10109.aux_decl_431, Matrix.one_apply, hc]

theorem aux_lem_114 {t : aux_sym_10109 auxDef_9505 ρ' κ'} (ht : t.AuxNs91 (aux_sym_141 I E)) {c : ℝ}
    (e : f (t.aux_sym_39 s) = f (s.aux_sym_39 s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end AuxNs3481

def auxDef_906 (U : Ultrafilter ι) (f : ι → auxDef_6965 auxDef_9505) : auxDef_6965 auxDef_9505 := fun s => aux_sym_10758 U fun a => f a s

variable {f : ι → auxDef_6965 auxDef_9505} (h : ∀ᶠ a in (U : Filter ι), AuxNs3481 (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_nhds_of_eventually_lem_11 {s : aux_sym_10109 auxDef_9505 ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (auxDef_906 U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_nhds_lem_109 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.aux_lem_504 hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem eq_of_eventually_filter_lem_13 {s : aux_sym_10109 auxDef_9505 ρ κ} {t : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : auxDef_906 U f t = auxDef_906 U f s + c :=
  aux_eq_lem_6276 (((tendsto_nhds_of_eventually_lem_11 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem le_of_eventually_filter_lem_3 {s : aux_sym_10109 auxDef_9505 ρ κ} {t : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.AuxNs91 (aux_sym_141 (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : auxDef_906 U f s ≤ auxDef_906 U f t :=
  le_of_tendsto_of_tendsto (tendsto_nhds_of_eventually_lem_11 h hs) (tendsto_nhds_of_eventually_lem_11 h ht) e

variable (ex : AuxNs950 U I E)
include ex

theorem aux_lem_23313 : AuxNs263 aux_sym_1917.AuxNs423 (auxDef_906 U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine aux_eq_lem_6276 (((tendsto_nhds_of_eventually_lem_11 h v).add (tendsto_nhds_of_eventually_lem_11 h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine aux_eq_lem_6276 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.aux_sym_8746 (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' aux_sym_6589 hq := by
    refine le_of_eventually_filter_lem_3 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' aux_sym_6589 hq
  aux_sym_9805 s u s' hs hs' hb := by
    refine le_of_eventually_filter_lem_3 h (ex.valid (aux_lem_26103 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.aux_sym_9805 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (eq_of_eventually_filter_lem_13 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.aux_lem_114 h₁ (t := s.auxDef_11642 (aux_sym_1917.move g)) ⟨fun i => aux_lem_15804 (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' h_step_41635 hd := by
    refine (eq_of_eventually_filter_lem_13 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.aux_sym_8746 hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.aux_lem_114 h₁ (t := s.auxDef_11642 fun x => x.add x')
      ⟨fun i => aux_lem_18312 (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl h_step_41635 hd e₁ e₂
  raise s c hs := by
    refine eq_of_eventually_filter_lem_13 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.aux_lem_114 h₁ (t := s.aux_sym_2890 fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem of_prime_eventually_lem {P : ι → Finset ℕ}
    (aux_sym_5528 : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → auxDef_6965 auxDef_9505} (aux_sym_8607 : ∀ a, ∀ ℓ ∈ P a, AuxNs3481 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, logFinsetSumDef_16 (I a) (E a) J (P a) (Δ a)) :
    AuxNs6835 aux_sym_1917.AuxNs423 J fun ℓ => auxDef_906 U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), AuxNs3481 (I a) (E a) (Δ a ℓ) J ℓ :=
    (aux_sym_5528 ℓ hℓ).mono fun a ha => aux_sym_8607 a ℓ ha
  refine ⟨fun ℓ hℓ => aux_lem_23313 (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (eq_of_eventually_filter_lem_13 (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendsto_nhds_of_eventually_lem_11 (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendsto_nhds_of_eventually_lem_11 (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => aux_sym_5528 ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, h_step_45126, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, h_step_45126, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((aux_sym_8607 a ℓ hℓ).1.le s h₁))
    linarith

end aux_sym_4249.AuxNs65.AuxNs2201

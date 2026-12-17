module

public import Proofs.Matrix.MatrixTendstoEventually2
import Proofs.Matrix.MatrixFinset3
import Proofs.Finset.FinsetMod4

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
    ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.aux_sym_8746 (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : AuxNs4763 g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => AuxNs2836.aux_lem_29551 h

end AuxNs950

def AuxNs3481 (I : Finset auxDef_9505) (E : Finset ℝ) (f J : auxDef_6965 auxDef_9505) (ℓ : ℕ) : Prop :=
  AuxStruct60 I E f J ℓ ∧ auxDef_8683 I E f ∧ sumDef_174 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : auxDef_6965 auxDef_9505} {ℓ : ℕ}

namespace AuxNs3481
variable {I : Finset auxDef_9505} {E : Finset ℝ} {f : auxDef_6965 auxDef_9505} (h : AuxNs3481 I E f J ℓ) {s : aux_sym_10109 auxDef_9505 ρ κ}
  (hs : s.AuxNs91 (aux_sym_141 I E))
include h hs

theorem aux_lem_504 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have aux_sym_6637 : AuxNs5559 (aux_sym_10109.aux_decl_431 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (aux_sym_6637.le h.1.mono (aux_lem_4578 (fun _ => hs.1 _) _) hs)

theorem aux_lem_114 {t : aux_sym_10109 auxDef_9505 ρ' κ'} (ht : t.AuxNs91 (aux_sym_141 I E)) {c : ℝ} (e : f (t.aux_sym_39 s) = f (s.aux_sym_39 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.aux_sym_39 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.aux_sym_39 s) = f s + f s := h.2.1 s s hs hs
  linarith

end AuxNs3481

def auxDef_906 (U : Ultrafilter ι) (f : ι → auxDef_6965 auxDef_9505) : auxDef_6965 auxDef_9505 := fun s => aux_sym_10758 U fun a => f a s

variable {f : ι → auxDef_6965 auxDef_9505} (h : ∀ᶠ a in (U : Filter ι), AuxNs3481 (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_nhds_of_eventually_lem_11 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (auxDef_906 U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_nhds_lem_109 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha aux_sym_6589
  exact abs_le_max_abs_abs (ha.aux_lem_504 aux_sym_6589 hc) (ha.1.le s aux_sym_6589)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem eq_of_eventually_filter_lem_13 {s : aux_sym_10109 auxDef_9505 ρ κ} {t : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : auxDef_906 U f t = auxDef_906 U f s + c :=
  aux_eq_lem_6276 (((tendsto_nhds_of_eventually_lem_11 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem le_of_eventually_filter_lem_3 {s : aux_sym_10109 auxDef_9505 ρ κ} {t : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.AuxNs91 (aux_sym_141 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.AuxNs91 (aux_sym_141 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    auxDef_906 U f s ≤ auxDef_906 U f t :=
  le_of_tendsto_of_tendsto (tendsto_nhds_of_eventually_lem_11 h hs) (tendsto_nhds_of_eventually_lem_11 h ht) e

variable (ex : AuxNs950 U I E)
include ex

theorem aux_lem_23313 : AuxNs263 aux_sym_1917.AuxNs423 (auxDef_906 U f) where
  add s s' hs hs' := by
    refine aux_eq_lem_6276 (((tendsto_nhds_of_eventually_lem_11 h (ex.valid hs)).add (tendsto_nhds_of_eventually_lem_11 h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha aux_sym_6589 hv'
    exact (ha.2.1 s s' aux_sym_6589 hv').symm
  diag x β hx := by
    refine aux_eq_lem_6276 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (aux_lem_4578 hx β)] with a ha aux_sym_6589
    exact (ha.2.2 x β aux_sym_6589.1).symm
  mono s s' p p' q hs hs' e e' aux_sym_6589 hq := by
    refine le_of_eventually_filter_lem_3 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' aux_sym_6589 hq
  aux_sym_9805 s u s' hs hs' hu := by
    refine le_of_eventually_filter_lem_3 h (ex.valid (aux_lem_26103 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.aux_sym_9805 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (eq_of_eventually_filter_lem_13 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha aux_sym_6589 aux_sym_9758
    exact ha.aux_lem_114 (t := s.auxDef_11642 (aux_sym_1917.move g)) aux_sym_6589 ⟨fun i => aux_lem_15804 (aux_sym_6589.1 i) aux_sym_9758, aux_sym_6589.2⟩
      ((ha.1.move s s g aux_sym_6589 aux_sym_6589 aux_sym_9758).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' aux_sym_10396 hd := by
    refine (eq_of_eventually_filter_lem_13 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.aux_sym_8746 hx', ex.names I₁, ex.names I₂] with a ha aux_sym_6589 loc h₁ h₂
    exact ha.aux_lem_114 (t := s.auxDef_11642 fun x => x.add x') aux_sym_6589 ⟨fun i => aux_lem_18312 (aux_sym_6589.1 i) loc, aux_sym_6589.2⟩
      ((ha.1.context s s I₁ I₂ x' aux_sym_6589 aux_sym_6589 on loc aux_sym_10396 hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine eq_of_eventually_filter_lem_13 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha aux_sym_6589
    exact ha.aux_lem_114 (t := s.aux_sym_2890 fun i => s.β i + c) aux_sym_6589 aux_sym_6589 (ha.1.raise s s c aux_sym_6589 aux_sym_6589)

theorem aux_eq_lem_8439 [DecidableEq κ] {s : aux_sym_10109 auxDef_9505 ρ κ} {i : κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs423)
    (hi : (s.aux_decl_835 i ℓ 1).AuxNs91 aux_sym_1917.AuxNs423) : auxDef_906 U f (s.aux_decl_835 i ℓ 1) = auxDef_906 U f s := by
  refine (eq_of_eventually_filter_lem_13 h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem aux_le_lem_7682 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs423) : auxDef_906 U f s ≤ J s := by
  refine le_of_tendsto (tendsto_nhds_of_eventually_lem_11 h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha aux_sym_6589
  exact ha.1.le s aux_sym_6589

omit h in
theorem of_prime_eventually_lem {P : ι → Finset ℕ} (aux_sym_5528 : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → auxDef_6965 auxDef_9505} (aux_sym_8607 : ∀ a, ∀ ℓ ∈ P a, AuxNs3481 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, logFinsetSumDef_16 (I a) (E a) J (P a) (Δ a)) :
    AuxNs6835 aux_sym_1917.AuxNs423 J fun ℓ => auxDef_906 U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), AuxNs3481 (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (aux_sym_5528 _ hℓ).mono fun a => aux_sym_8607 a _
  { aux_sym_8186 := fun _ hℓ => aux_lem_23313 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => aux_eq_lem_8439 (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => aux_le_lem_7682 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - auxDef_906 U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_nhds_of_eventually_lem_11 (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => aux_sym_5528 ℓ (hP ℓ hℓ)
      obtain ⟨a, aux_sym_3679, aux_sym_6589, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, aux_sym_8509, aux_sym_4185⟩ := star a s aux_sym_6589 (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((aux_sym_8607 a ℓ hℓ).1.le s aux_sym_6589))
      exact ⟨sh, w, share, aux_sym_8509, by linarith⟩ }

end aux_sym_4249.AuxNs65.AuxNs2201

module

public import Proofs.Measure.MeasureIntegralFilterEq11
public import Proofs.Measure.MeasureFilterEnnrealLe8
public import Proofs.Measure.MeasureIntegrableIntegral69

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

theorem integral_eq_of_finset_lem_2 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : aux_sym_6440 L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integralDef_6 deg z = ∫ a, finsetDef_193 (fun D => deg (F D)) f a := by
  have e : ∀ a, finsetDef_193 (fun D => deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a => by simp only [finsetDef_193, step, top]
  rw [aux_sym_6440.integralDef_6]
  exact (integral_le_of_integrable_lem_5 ((integrable_of_finset_lem h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ fun a => (e a).symm))

section aux_sym_6503
variable {x y : aux_sym_6440 L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def aux_decl_89 (x y : aux_sym_6440 L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem le_of_finset_lem_19 {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ aux_decl_89 x y β γ D :=
  Finset.le_sup (f := fun p => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem eq_of_finset_lem_431 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    aux_decl_89 x y β γ (D ∪ E) = aux_decl_89 x y β γ D ⊔ aux_decl_89 x y β γ E :=
  Finset.sup_union

theorem eq_of_finset_lem_58 (hx : AuxNs896 x β) (hy : AuxNs896 y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    aux_decl_89 x y β γ (D ∩ E) = aux_decl_89 x y β γ D ⊓ aux_decl_89 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((of_finset_lem_206 (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq => ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact le_of_finset_lem_19 (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem finset_eq_lem_128 (hx : AuxNs896 x β) (hy : AuxNs896 y γ) : aux_decl_89 x y β γ Finset.univ = ⊤ :=
  eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hx.top, hy.top])

theorem finset_le_lem_26 (hx : AuxNs896 x β) (hy : AuxNs896 y γ) (a : ℝ) :
    x.step a = aux_decl_89 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem finset_le_lem_16 (hx : AuxNs896 x β) (hy : AuxNs896 y γ) (a : ℝ) :
    y.step a = aux_decl_89 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

theorem finset_le_lem_19 (fin : (range x.step).Finite) (hx : AuxNs896 x β) (hy : AuxNs896 y γ) (c : ℝ) :
    (aux_sym_39 x y).step c = aux_decl_89 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [i_sup_eq_lem_45 fin, hx.finset_i_sup_lem]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact le_of_finset_lem_19 (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem mem_of_finset_lem_71 {S : Sublattice L} (hx : AuxNs896 x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : aux_decl_89 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.aux_decl_417
  exact Finset.sup_mem (S : Set L) (ha ▸ hxS a) (fun _ h _ h' => S.sup_mem h h') D _
    fun p _ => S.inf_mem (hxS _) (hyS _)
end aux_sym_6503

theorem aux_le_lem_6268 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : aux_sym_6440 L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (aux_sym_39 x y) := by
  obtain ⟨n, β, hβ⟩ := aux_lem_16527 hx
  obtain ⟨m, γ, hγ⟩ := aux_lem_16527 hy
  have e0 : deg (aux_decl_89 x y β γ ∅) = 0 := by simpa [aux_decl_89] using h0
  have top := finset_eq_lem_128 hβ hγ
  rw [integral_eq_of_finset_lem_2 e0 top (finset_le_lem_26 hβ hγ), integral_eq_of_finset_lem_2 e0 top (finset_le_lem_16 hβ hγ),
    integral_eq_of_finset_lem_2 e0 top (finset_le_lem_19 hx hβ hγ)]
  refine integral_le_of_finset_lem e0 (fun D E hD hE => ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [eq_of_finset_lem_431, eq_of_finset_lem_58 hβ hγ hD hE]
    exact sup _ (mem_of_finset_lem_71 hβ hxS hyS D) _ (mem_of_finset_lem_71 hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)

end aux_sym_4249.aux_sym_6440.AuxNs4192

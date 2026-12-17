module

public import Proofs.Measure.MeasureMatrixDet27

@[expose] public section

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6342

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem aux_lem_26423 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : auxDef_270 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem aux_eq_zero_lem_660 (φ : AuxNs781 p) {x : auxDef_270 p} (hx : ∀ m, x (ι m) = 0) : aux_decl_995 ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem aux_eq_zero_lem_157 (φ : AuxNs781 p) {n : ℕ} (h : n ∉ Set.range ι) : aux_decl_995 ι φ (e p n) = 0 :=
  aux_eq_zero_lem_660 φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem aux_eq_zero_lem_1450 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : AuxNs781 p) (v : auxDef_270 p) :
    aux_decl_995 ι φ (aux_sym_2184 ι' v) = 0 :=
  aux_eq_zero_lem_660 φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem aux_ne_zero_lem_704 {v : auxDef_270 p} (h : v ≠ 0) : aux_sym_2184 ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem aux_eq_lem_5775 {g : AuxNs6406 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : auxDef_270 p) : g.1 (aux_sym_2184 ι v) = aux_sym_2184 ι v :=
  LinearMap.congr_fun (aux_lem_26423 (f := g.1.toLinearMap ∘ₗ aux_sym_2184 ι) (g := aux_sym_2184 ι) fun n => by
    simp [aux_eq_lem_5739, h]) v

def AuxNs463 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : AuxNs6406 p →* AuxNs6406 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (aux_sym_2184 (t l) v) = aux_sym_2184 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev AuxNs2807 (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem aux_lem_28873 {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) (s : Finset L) :
    ∃ δ : AuxNs6406 p →* AuxNs6406 p, AuxNs463 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s aux_sym_10975 ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := aux_eq_lem_2856 (p := p) (t a)
    have h_step_48822 : ∀ g v, (δ g).1 (aux_sym_2184 (t a) v) = aux_sym_2184 (t a) v := fun g =>
      aux_eq_lem_5775 fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl aux_sym_10975)) ⟨k, rfl⟩
    have h_step_33735 : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (aux_sym_2184 (t l) v) = aux_sym_2184 (t l) v := fun g l hl =>
      aux_eq_lem_5775 fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl aux_sym_10975)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (aux_lem_26423 fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← aux_eq_lem_5739, h_step_48822, (hρ h).1, h_step_48822]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← aux_eq_lem_5739, (hδ g).1 l hl, h_step_33735 h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [h_step_48822, (hρ g).1]
      · rw [(hδ g).1 l hl, h_step_33735 g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem AuxNs463.aux_decl_593 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) {δ : AuxNs6406 p →* AuxNs6406 p}
    (h : AuxNs463 t Finset.univ δ)
    (g : AuxNs6406 p) (l : L) (φ : AuxNs781 p) : aux_decl_593 (δ g) (aux_decl_995 (t l) φ) = aux_decl_995 (t l) (aux_decl_593 g φ) := by
  refine aux_lem_26423 fun n => ?_
  show aux_decl_995 (t l) φ ((δ g)⁻¹.1 (e p n)) = aux_decl_995 (t l) (aux_sym_4249.aux_sym_1256.aux_decl_593 g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← aux_eq_lem_5739, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [aux_eq_lem_7573, aux_eq_lem_7573]; rfl
    · rw [aux_eq_zero_lem_1450 (ht hl), aux_eq_zero_lem_1450 (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [aux_eq_zero_lem_157 _ (hb l)]

end aux_sym_4249.aux_sym_1256.AuxNs6342

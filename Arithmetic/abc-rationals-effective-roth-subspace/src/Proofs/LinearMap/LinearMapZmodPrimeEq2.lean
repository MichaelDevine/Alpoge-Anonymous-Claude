module

public import Proofs.Measure.MeasureMatrixDet7

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem aux_lem_26423 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : auxDef_270 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem aux_eq_zero_lem_157 (φ : AuxNs781 p) {n : ℕ} (h : n ∉ Set.range ι) : aux_decl_995 ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [aux_decl_995, LinearMap.comp_apply, this, map_zero]

theorem aux_eq_zero_lem_1450 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : AuxNs781 p) (v : auxDef_270 p) :
    aux_decl_995 ι φ (aux_sym_2184 ι' v) = 0 :=
  LinearMap.congr_fun (f := aux_decl_995 ι φ ∘ₗ aux_sym_2184 ι') (g := 0) (aux_lem_26423 fun n => by
    rw [LinearMap.comp_apply, aux_eq_lem_5739]
    exact aux_eq_zero_lem_157 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem aux_ne_zero_lem_704 {v : auxDef_270 p} (h : v ≠ 0) : aux_sym_2184 ι v ≠ 0 := fun e => h (aux_injective_lem_230 ι (e.trans (map_zero _).symm))

theorem aux_eq_lem_5775 {g : AuxNs6406 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : auxDef_270 p) : g.1 (aux_sym_2184 ι v) = aux_sym_2184 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ aux_sym_2184 ι) (g := aux_sym_2184 ι) (aux_lem_26423 fun n => by simpa using h n) v

def AuxNs463 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : AuxNs6406 p →* AuxNs6406 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (aux_sym_2184 (t l) v) = aux_sym_2184 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev AuxNs2807 (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem aux_lem_28873 {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) (s : Finset L) : ∃ δ : AuxNs6406 p →* AuxNs6406 p, AuxNs463 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (aux_sym_2184 (t a) v) = aux_sym_2184 (t a) v := fun g => aux_eq_lem_5775 fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have aux_sym_6542 : ∀ g, ∀ l ∈ s, ∀ v, (aux_sym_1669 p (t a) g).1 (aux_sym_2184 (t l) v) = aux_sym_2184 (t l) v := fun g l hl => aux_eq_lem_5775 fun n =>
      aux_eq_lem_13919 _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (aux_sym_1669 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (aux_lem_26423 fun n => by
        change (aux_sym_1669 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((aux_sym_1669 p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← aux_eq_lem_5739, new, aux_eq_lem_6271, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← aux_eq_lem_5739, (hδ h).1 l hl, aux_sym_6542 g l hl, aux_sym_6542 g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, aux_eq_lem_13919 _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => aux_sym_1669 p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (aux_sym_1669 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, aux_eq_lem_6271]
      · rw [(hδ g).1 l hl, aux_sym_6542 g l hl]
    · change (aux_sym_1669 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), aux_eq_lem_13919 _ g (hn a (Finset.mem_insert_self a s))]

theorem AuxNs463.aux_decl_593 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t) {δ : AuxNs6406 p →* AuxNs6406 p} (h : AuxNs463 t Finset.univ δ)
    (g : AuxNs6406 p) (l : L) (φ : AuxNs781 p) : aux_decl_593 (δ g) (aux_decl_995 (t l) φ) = aux_decl_995 (t l) (aux_decl_593 g φ) := aux_lem_26423 fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change aux_decl_995 (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← aux_eq_lem_5739, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [aux_eq_lem_7573, aux_eq_lem_7573]; rfl
    · rw [aux_eq_zero_lem_1450 (ht ne), aux_eq_zero_lem_1450 (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, aux_eq_zero_lem_157 _ fun h' => h₁ ⟨l, h'⟩,
      aux_eq_zero_lem_157 _ fun h' => h₁ ⟨l, h'⟩]

end aux_sym_4249.aux_sym_1256.AuxNs6342

import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe12

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_decl_49 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (bl' : aux_sym_4553) (al : subfieldComplexDef_7) {j M M' v D : ℕ} (L : aux_sym_8736 g M) (L' : aux_sym_8736 g M')
    (h_step_21805 : ∀ i ≤ j, aux_sym_8736 (g * i) M') {ι : aux_sym_3063 g r M → aux_sym_3063 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (aux_sym_3628 (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : aux_sym_5787 𝔩 τ₀) (hV : V ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : aux_sym_3628 (g + r) → Fin v → ℂ} {ok : aux_sym_3628 (g + r) → Prop} (aux_sym_8061 : ∀ φ, AuxNs217 D φ → (∃ u, φ u ≠ 0) → ∃ W, aux_sym_8288 M W ∧ W ⊆ V ∧
      aux_sym_3724 M W < aux_sym_3724 M V ∧ ∃ (Θ : MvPolynomial (aux_sym_3063 g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, AuxNs217 D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → aux_sym_3628 (g + r), (∀ i, p i ∈ V ∧ p i ∈ aux_sym_179 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, aux_sym_5355 (𝔩 ⊓ aux_decl_364 (p i)) (p i) + m * (aux_sym_3558 M V + 1) ≤ m * aux_sym_5355 𝔩 τ₀ + aux_sym_332 K (co M' (aux_sym_3452 m p)) := by
  obtain ⟨⟨𝒯, aux_sym_1403⟩, -⟩ := b.aux_sym_4840 g r M _ _ L.good
  obtain ⟨⟨h_step_53088, aux_sym_6072⟩, -⟩ := b.aux_sym_4840 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, aux_sym_838⟩ := ih (by omega) _ ((of_complex_lem_207 hΦ).1 _) ⟨_, (congrArg Φ (eq_of_complex_lem_153 u)).trans_ne hu⟩
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, Θ, e, t1, ⟨T, t2, aux_sym_9222⟩, aux_sym_8421⟩ := aux_sym_8061 _ ((of_complex_lem_207 hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.of_subfield_complex_lem_17 K (co M' (aux_sym_3452 m p))
    have aux_sym_1123 := aux_lem_28283 (K := aux_sym_4696 K (co M' (aux_sym_3452 m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', aux_sym_1323, aux_sym_1492⟩ := (G.f.fld_1557 _ _ _ _ _ aux_sym_1403).1 W _ aux_sym_3055 (Set.countable_coe_iff.1 aux_sym_1123)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (aux_sym_2416 aux_sym_1323)
    have pr := (((b.aux_sym_9596 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [eq_of_complex_lem_786 _ pr] at aux_sym_1492
    have aux_sym_4257 := (aux_sym_2832.aux_sym_220.aux_lem_14402 aux_sym_3055.1 hq.1 (aux_sym_2832.aux_sym_220.aux_sym_840 aux_sym_3055.1 aux_sym_1323) pr).1 aux_sym_1323
    obtain ⟨aux_sym_9003, aux_sym_6212⟩ := aux_sym_8421 q fun z => aux_sym_9222 ((aux_sym_1492 t2).2 _ ⟨e, Θ, t1, fun d => mem_of_complex_lem_103 ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, aux_sym_8244⟩ := L.gen r (aux_decl_91 (aux_sym_4696 K (co M' (aux_sym_3452 m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := aux_sym_8244 W aux_sym_4257 aux_sym_1492
    have r2 : aux_sym_3558 M W ≤ _ := ((G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1).2.2.2.1 _ _ aux_sym_1492).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (aux_sym_1403.ne q hq.1) (aux_sym_1403.ne q hq.1)).2.2.2 _ aux_le_lem_5178).1).trans
      (aux_le_lem_6591 k.hRK (aux_sym_6072.ne q hq.1) (aux_sym_1403.ne q hq.1) fun c c' => aux_lem_4536 (by rw [hι, hι]; exact aux_mem_lem_1669 _ _ _ _))))
    have aux_sym_1252 := al.2 _ _ g r M' K (h_step_21805 m (by omega)) L' _ ms q hq.1
    have aux_sym_8663 := aux_sym_2944 l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨aux_sym_2416 aux_sym_4257, hq, aux_sym_9003⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← eq_of_complex_lem_153 fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using aux_sym_6212
    · have : aux_sym_3452 (m + 1) (Fin.snoc p q) = aux_sym_2836 (aux_sym_3452 m p) q := by rw [aux_sym_3452, Fin.init_snoc, Fin.snoc_last]
      have aux_sym_1726 : aux_sym_332 K (co M' (aux_sym_3452 m p)) + aux_sym_332 (aux_sym_4696 K (co M' (aux_sym_3452 m p))) (co M' q) ≤ aux_sym_332 K (co M' (aux_sym_3452 (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact aux_sym_1252
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end aux_sym_2832.aux_sym_604

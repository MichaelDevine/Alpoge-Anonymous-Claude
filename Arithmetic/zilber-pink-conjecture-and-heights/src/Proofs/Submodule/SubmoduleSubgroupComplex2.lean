import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
namespace AuxNs5875.aux_sym_7689
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 Filter
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)}

theorem eventually_filter_lem_3 (x : aux_sym_3583 n ℚ) : ∀ᶠ s in atTop, aux_sym_4554 s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem eventually_filter_lem_19 (D : aux_sym_2482 n) : ∀ᶠ s in atTop, aux_sym_270 D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((eventually_filter_lem_3 _).and ((T.eventually_all.2 fun x _ => eventually_filter_lem_3 x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem eventually_filter_lem_38 (h : AuxNs1671.AuxNs326 D μ₀ Γ) : ∀ᶠ s in atTop, AuxNs73 D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem aux_lem_27385 {δ δ' : ℕ} {V} (h : AuxNs200 D μ₀ Γ δ V) (l : δ ≤ δ') : AuxNs200 D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem aux_sym_6802 : auxDef_12482 := fun _ em aux_sym_8744 lm pa mp aux_sym_6198 aux_sym_9982 aux_sym_7769 S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_8744 n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := aux_sym_7769 n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, aux_sym_7098⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  obtain ⟨d1, d2⟩ := aux_sym_7098 (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => aux_lem_27385 ((d δ).2 Z v) le_self_add⟩
  have aux_sym_10146 : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := ((eventually_ge_atTop 65536).and ((eventually_filter_lem_19 D).and ((eventually_filter_lem_38 gp.1).and (eventually_filter_lem_38 ar)))).exists
  exact ⟨_, aux_sym_9982 n D μ₀ h₀ Λ Γ R _ r1 r2 aux_sym_1252 aux_sym_8663 (fun x z l => aux_sym_10146 ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (aux_sym_10146 l)) _)))
    (aux_sym_6198 n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 aux_sym_1403 s1 s2 le_add_self le_self_add aux_sym_10146
      (fun _ => le_add_self) d1 d2 f))⟩
end AuxNs5875.aux_sym_7689

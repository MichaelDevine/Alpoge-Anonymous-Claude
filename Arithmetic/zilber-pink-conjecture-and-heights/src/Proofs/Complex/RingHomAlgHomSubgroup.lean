import Proofs.Polynomial.PolyIdealRingHomMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

theorem aux_sym_8217 (cn : auxDef_13077) (aux_sym_6682 : auxDef_6731) (aux_sym_9412 : auxDef_3965) (eg : finsetDef_129) : subgroupDef_21 := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, aux_sym_3724, aux_sym_1573⟩ := id G
  obtain ⟨w, u⟩ := aux_sym_1573.aux_sym_3533
  have h1 : ∀ f ∈ m.B V ⊥, auxDef_2385 m V f → ∀ y, m.aux_sym_3628 V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := aux_sym_5619 h
    exact aux_sym_79 G a (T.ev y : T.R →+* ℂ) V (aux_mem_lem_769 h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      aux_eq_lem_9955 (T.ρ g).toRingEquiv f ▸ (comap_iff_of_ring_hom_lem_10 w _ _).1 (n _ (u.aux_sym_254 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, AuxNs6466 V Δ x f → auxDef_2385 m V f := fun f a v w u =>
    aux_sym_79 G a T.ι w (u.int (m.aux_sym_7997.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => aux_lem_11393 v (le o') η o t r
  refine ⟨h2, fun cp r Δ' aux_sym_9982 f a f' a' aux_sym_6690 v => ?_⟩
  obtain ⟨I, τ, k⟩ := (aux_sym_9412 T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, auxDef_1495 m V y I τ → m.AuxNs243 aux_sym_4014 y → aux_sym_4592 V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      auxDef_2385 m V f := fun f a aux_sym_6690 η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (aux_sym_9412 T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← aux_eq_lem_12397]
      exact (aux_sym_192 aux_sym_6682 G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[aux_sym_4014] T.R)) (fun f => (k.2.2.1 _).trans (aux_eq_lem_303 ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (aux_sym_6690 _ _ _ k' fun i => aux_eq_lem_303 (γ * η) x _ ▸ aux_sym_138 r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.aux_sym_2867 η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp aux_sym_3724 aux_sym_1573 cp A l.1 l.2.1 e w w' u u' _
      (m.aux_sym_7997.2 ⟨fx _ (Finset.mem_singleton_self _), (m.aux_sym_7997.1 b).2⟩) s) _ (((K η o).1.2 _).2 (aux_sym_1032 K h o' r))
  have := Subgroup.fintypeOfIndexNeZero aux_sym_9982
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine aux_lem_11712 V ?_ (prod_mem fun q _ => aux_mem_lem_769 (aux_sym_1032 K h o r) (b q))
    rw [aux_eq_lem_303, T.aux_sym_1126, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := aux_lem_20563 w this
  rw [map_mul, map_mul T.ι] at e
  exact (aux_lt_lem_280 w e).imp (h3 f a (fun y I τ k r => (aux_sym_6690 y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (aux_sym_6690 y I τ k r).2) _ q.out.2)

end aux_sym_6671.aux_sym_3000.AuxNs2729

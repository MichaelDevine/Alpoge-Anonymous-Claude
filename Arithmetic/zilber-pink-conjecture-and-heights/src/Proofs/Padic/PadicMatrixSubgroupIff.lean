import Proofs.Padic.PadicMatrixSubgroupLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1318
open Matrix L
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816)
theorem aux_iff_lem_396 {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ aux_decl_411 {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem aux_lem_14750 {n N : ℕ} {a a' : aux_sym_5566 n} (h : aux_sym_10647 N a.1) (e : ∀ l : aux_sym_7730, ∃ κ, aux_sym_5701 (aux_sym_10744 l) 1 κ ∧ aux_sym_8265 l a' = κ⁻¹ * aux_sym_8265 l a * κ) : aux_sym_10647 N a'.1 :=
  (aux_iff_lem_142 h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using aux_lem_9406 (aux_lem_9406 (aux_lem_32661 p) ((aux_iff_lem_142 h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem aux_sym_1361 (aux_sym_547 : complexFinsetCardDef_5) (aux_sym_7138 : AuxNs3054) : complexProdDef_20 := fun n => by
  classical
  obtain ⟨c, h0⟩ := aux_sym_547 n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx aux_sym_1254 => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).aux_sym_1303
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ aux_sym_10647 N a.1) ∧ (∀ l ∉ g.T, aux_sym_8265 l.1 a ∈ AuxNs6851 D M l) ∧ ∀ l : g.T, ∃ κ ∈ aux_sym_5953 D.L l.1,
      aux_sym_8265 l.1 e.1 = κ⁻¹ * aux_sym_8265 l.1 δ * κ ∧ aux_sym_8265 l.1 e.2 = κ⁻¹ * aux_sym_8265 l.1 w * κ ∧ ↑(κ * aux_sym_8265 l.1 a) ∈ 𝒱 l}) hn em (aux_sym_5190 g) fun e =>
    ⟨fun a ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ => ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (aux_iff_lem_611 three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ aux_sym_10647 N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (aux_sym_5404 a p).1) (inv_mem g1),
        aux_lem_14750 (aux_sym_5404 a p).2 fun l => ⟨_, aux_lem_32661 (aux_lem_27778 (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 aux_sym_8407, fun o => aux_sym_6691 (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (aux_le_lem_5754 (norm_nonneg _) ((aux_lem_18451 3).trans (n1 l p).ge) (aux_lem_18451 M) (g2 l)) (aux_sym_9087 l p)
      · obtain ⟨κ, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_7089 l
        refine ⟨_, mul_mem aux_sym_5336 (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, aux_sym_5555, aux_sym_3657] <;> group⟩, by
      generalize_proofs
      set S : Set (aux_sym_5566 D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ aux_sym_5336 aux_sym_5555 aux_sym_3657 _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * aux_sym_8265 l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, aux_sym_8753, aux_sym_10939, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : aux_sym_9710 D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(aux_sym_5953 _ _).mul_mem (aux_sym_5336 l) (inv_mem u1), aux_iff_lem_396.2 ⟨t _ ((aux_sym_5555 l).symm.trans aux_sym_8753), t _ ((aux_sym_3657 l).symm.trans aux_sym_10939)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, aux_sym_1252⟩ := aux_lem_184 Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := aux_sym_1252 ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (aux_iff_lem_2013 g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact aux_le_lem_9400 g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ aux_sym_7014 aux_sym_619 u u1 aux_sym_8753 using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := aux_sym_7138 D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have aux_sym_9084 := (aux_iff_lem_142 m).2 (aux_lem_6960 g hq)
  have t := fun l => mem_of_norm_lem_12 m (mem_of_prime_lem_57 hq.1 _) (aux_sym_9084 l) (p2 l)
  have t0 : ∀ l ∉ g.T, aux_sym_8265 l.1 (q⁻¹ * (p * q)) ∈ AuxNs6851 D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * aux_sym_8265 l.1 (p * q) ∈ aux_sym_5953 D.L l := fun l h => by
    convert mul_mem (aux_sym_8753 l) ((g.lo l).aux_sym_5807.1 (mul_mem (s2 l) (aux_le_lem_9400 g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have aux_sym_4629 : ∀ (l : aux_sym_7730) a, aux_sym_8265 l a * ζ l = ζ l * aux_sym_8265 l a →
      aux_sym_8265 l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * aux_sym_8265 l ρ)⁻¹ * aux_sym_8265 l a * ((ζ l)⁻¹ * aux_sym_8265 l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : aux_sym_7730, aux_sym_8265 l a * ζ l = ζ l * aux_sym_8265 l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ aux_sym_10647 N (ρ⁻¹ * a * ρ).1) ∧
      aux_sym_816 (ρ⁻¹ * a * ρ).1 (aux_sym_816 ρ⁻¹.1 x) = aux_sym_816 ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (aux_sym_1254 a b).1) r1,
    aux_lem_14750 (aux_sym_1254 a b).2.1 fun l => if h : l ∈ g.T then ⟨_, aux_lem_27778 (t1 l h), aux_sym_4629 l a (e l)⟩ else ⟨aux_sym_8265 l ρ, by
      simpa [n1 l h] using aux_lem_9406 (aux_sym_9084 l) (aux_lem_27778 (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← aux_eq_lem_8987, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, aux_eq_lem_8987, (aux_sym_1254 a b).2.2]⟩
  have e1 := fun l => (aux_iff_lem_396.1 (aux_sym_7014 l).2).1
  have e2 := fun l => (aux_iff_lem_396.1 (aux_sym_7014 l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, aux_sym_4629 _ _ (e1 l), aux_sym_4629 _ _ (e2 l), ?_⟩⟩, _, aux_mem_lem_2223 (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← aux_eq_lem_8987, ← Units.val_mul]; congr 2; group⟩
  convert aux_sym_619 l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end aux_sym_6671.aux_sym_6929.AuxNs1318

import Proofs.IntermediateField.IntermediateFieldMatrixDet19
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_1455
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem of_complex_lem_532 {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : aux_sym_4592 V A) (a' : aux_sym_4592 V A') (b : aux_sym_4592 V B) (b' : aux_sym_4592 V B')
    (u : aux_sym_4592 V U) (u' : aux_sym_4592 V U') (z : aux_sym_4592 V Z) (z' : aux_sym_4592 V Z') (h1 : aux_sym_10453 V (A * B - U)) (h2 : aux_sym_10453 V (A' * B' - U'))
    (h3 : aux_sym_10453 V (U * B' * Z - U' * B * Z')) (h4 : ¬ aux_sym_10453 V (B * B')) : aux_sym_10453 V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, aux_sym_4592 V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have aux_sym_10448 : ∀ G : MvPowerSeries σ V, aux_sym_10453 V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, aux_sym_10448] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem aux_sym_7530 (inj : auxDef_3965) (cmp : auxDef_10406) : complexListProdDef_2 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c aux_sym_5026
  have aux_sym_9412 := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', aux_sym_5800 s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      aux_sym_5586 Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(aux_sym_9412 a).1, fun u b e => (aux_sym_9412 (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.aux_sym_1126, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.aux_sym_1126]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, aux_sym_5026⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (aux_sym_5491 m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, aux_sym_3389, e⟩ := fr (ψ (r (aux_sym_5491 m V i)))
  obtain ⟨u', b', h_step_18787, e'⟩ := fr (ψ (r (aux_sym_5491 m V j)))
  have id : ψ (r (aux_sym_5491 m V i)) * r (aux_sym_5491 m V j) ^ p = r (aux_sym_5491 m V i) ^ p * ψ (r (aux_sym_5491 m V j)) := by
    by_cases z : r (aux_sym_5491 m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have aux_sym_5336 := (h3 _).2 _ _ e
  have aux_sym_5555 := (h3 _).2 _ _ e'
  have aux_sym_3657 : aux_sym_10453 V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (aux_sym_9412 (u * b' * aux_sym_5491 m V j ^ p - u' * b * aux_sym_5491 m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have aux_sym_9236 : ¬ aux_sym_10453 V (τ (b.1 * b'.1)) := fun z => mul_ne_zero aux_sym_3389 h_step_18787 ((map_mul r b b').symm.trans ((R.1 _).2 ((aux_sym_9412 (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 ⊢
  exact of_complex_lem_532 (h3 (aux_sym_5491 m V i)).1 (h3 (aux_sym_5491 m V j)).1 (aux_sym_9412 b).1 (aux_sym_9412 b').1 (aux_sym_9412 u).1 (aux_sym_9412 u').1 (aux_sym_9412 (aux_sym_5491 m V j ^ p)).1 (aux_sym_9412 (aux_sym_5491 m V i ^ p)).1 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236

end aux_sym_6671.aux_sym_3000.aux_sym_1455

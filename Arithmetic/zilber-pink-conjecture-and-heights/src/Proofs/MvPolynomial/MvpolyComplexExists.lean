import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix61
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F.aux_sym_1183
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_4729.U.AuxStruct4

theorem aux_sym_8472 {n r M R k : ℕ} {L : MatrixSumStruct n} {J J' : Fin n → ℝ} (m : J' ∈ aux_sym_94 L J) {θ' : Fin r → aux_sym_2504 L J' → ℂ} {ζ C c} (a : AuxNs400 L J' θ' M R ζ)
    (b : AuxNs203 L J' θ' M ζ C k) (d : auxDef_147 L J' θ' M c) : ∃ θ : Fin r → aux_sym_2504 L J → ℂ, AuxNs400 L J θ M R ζ ∧ AuxNs203 L J θ M ζ C k ∧ auxDef_147 L J θ M c := by
  have h := aux_eq_lem_2490 L m
  have h' := aux_eq_lem_1704 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, mvpolySubgroupComplexDef_9 L (aux_sym_94 L J) (aux_sym_3558 L J) (aux_sym_5807 L J) θ M R ζ ∧
      complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ = complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' := by
    rw [← h, ← h', ← aux_eq_lem_1778 h]
    exact ⟨θ', (iff_of_complex_lem_59 L).1 a, rfl⟩
  refine ⟨θ, (iff_of_complex_lem_59 L).2 p, ?_⟩
  unfold AuxNs203 AuxNs1384 mvpolyComplexCoeffDef_13 auxDef_147 mvpolyComplexOptionDef_6 at *
  rw [show aux_decl_194 L J θ = aux_decl_194 L J' θ' from q, ← h, ← aux_eq_lem_1778 h, ← aux_eq_lem_12987 h h', ← aux_eq_lem_7677 h h', ← aux_eq_lem_8114 h h',
    ← aux_eq_lem_11447 h, ← aux_eq_lem_14548 h]
  exact ⟨b, d⟩
theorem aux_sym_5119 {F : ℕ → ℕ} (g : AuxStruct114 F) (h : ∀ R, aux_sym_6058 R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ aux_sym_10288 s := by
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have aux_sym_8407 : aux_sym_6058 (F (s + 65536)) := b.trans (aux_sym_4729.J.aux_le_lem_12 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := aux_sym_4729.J.aux_decl_751 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (aux_sym_8407.trans (aux_sym_4729.J.aux_le_lem_12 g _))).trans ((k ((h _ aux_sym_8407).trans (k ((h _ b).trans (k u))))).trans (aux_sym_4729.J.aux_decl_43 20 (by omega)))
theorem aux_lem_1839 : Q.auxDef_6280 := fun sp fr cm F ok aux_sym_2765 eq => by
  intro n L J M s m aux_sym_10448 M0 aux_sym_7414 l
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have r := aux_sym_4729.J.aux_le_lem_12 g
  have aux_sym_8008 : ∀ {x}, s ≤ x → aux_sym_270 L x := fun o => ⟨aux_sym_10448.1.trans o, fun a j k => (aux_sym_10448.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D (F (s + 65536)) := ⟨b.trans (r _), aux_sym_8008 (le_self_add.trans (r _)), aux_sym_4350⟩
  have l : AuxNs34 M (F (s + 65536)) := ⟨M0, aux_sym_7414, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  obtain ⟨a, a1, q, θ, ζ, z, aux_sym_1403, t, aux_sym_7755⟩ := aux_sym_2765 D _ M _ sd (aux_sym_6833 D) l
  have k := aux_sym_4428 g ok.aux_sym_8744.2 s
  have k' := aux_le_lem_151 (aux_sym_10288 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := aux_sym_8472 aux_sym_7167 (aux_lem_9369 (b := aux_sym_10288 s) aux_sym_1403 (by omega)) (fin sp fr M0 aux_sym_7414 z aux_sym_1403 t (ok.aux_sym_10990 D _ M _ sd (aux_sym_6833 D) l)
    (ok.aux_sym_822 D _ M _ sd (aux_sym_6833 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.aux_sym_8744.1.aux_sym_1305 _)) (k.trans k') (by omega))
    (c := fun ω => aux_sym_10288 (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := aux_sym_7755 _ T (b'.trans (g.mono o)) (eq D _ M _ (aux_sym_5021.aux_lem_32202 o sd) (aux_sym_6833 D) ⟨M0, aux_sym_7414, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (aux_sym_5119 g ok.aux_sym_8744.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, aux_sym_1601 _ P → aux_sym_1601 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end aux_sym_4729.F.aux_sym_1183

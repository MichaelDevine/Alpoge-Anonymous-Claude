module
public import Proofs.Submodule.SubmoduleZmodPrime5
import Proofs.Submodule.SubmoduleLinearMapZmod16

@[expose] public section
noncomputable section
namespace aux_sym_4249.AuxNs4096
open Filter aux_sym_1256 aux_sym_1256.aux_sym_7945
variable {p m : ℕ}

private theorem aux_le_lem_7376 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem aux_eq_lem_11951 (d : ℕ) :
    low p m d = aux_decl_431 (1 : aux_sym_2902 p m) fun _ : Fin d => m + 1 := by
  simp only [aux_decl_431, aux_decl_292, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [aux_sym_53, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : aux_sym_10453 p m}

private theorem aux_lem_23250 (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := aux_iff_lem_1587.1 hN
  refine AuxNs6279.aux_lem_19392 (Set.Finite.of_finite_image (f := fun K : aux_sym_10453 p m =>
    {x : N | (x : aux_sym_7019 p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem aux_lem_28873 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : aux_sym_2902 p m) (j : Fin d → ℕ),
    AuxNs4788.AuxStruct101 g d ∧ AuxNs4788.AuxStruct101 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = aux_decl_431 g j := by
  refine (aux_lem_23250 (aux_lem_15755 d) h).head_induction_on ⟨1, fun _ => m + 1, aux_lem_851 d,
    aux_lem_14983 (aux_lem_851 d), fun _ => le_rfl, aux_eq_lem_11951 d⟩ ?_
  rintro K _ aux_sym_5928 - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := AuxNs6279.aux_lt_lem_34 hj aux_sym_5928
  exact ⟨g * k, _, aux_lem_2273 hg hk, aux_lem_14983 (aux_lem_2273 hg hk), aux_le_lem_7376 hj l₀, rfl⟩

theorem AuxNs3625.aux_lem_18055 (h : AuxNs3625 N) : ∃ g, AuxStruct11 g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := aux_iff_lem_159.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := aux_lem_28873 le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := aux_lem_28873 (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show aux_sym_3399 g d = aux_sym_3399 1 d by
      simp only [aux_sym_3399]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact aux_eq_lem_689 hd

theorem aux_lem_21045 (hN : N.FG) (le : N₀ ≤ N) {P : aux_sym_10453 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : aux_sym_2902 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ aux_decl_431 g j → P (aux_decl_431 g j) →
      P (aux_decl_431 g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := aux_iff_lem_159.1 hN
  refine ((aux_lem_23250 hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ aux_sym_5928 ih hK' => ?_) le_rfl).2
  obtain ⟨h_step_44909, hP⟩ := ih (aux_sym_5928.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := aux_lem_28873 (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := AuxNs6279.aux_lt_lem_34 hj aux_sym_5928
  have := step (g * k) d _ l₀ (aux_le_lem_7376 hj l₀) (by have := hj l₀; simp; omega) h_step_44909 hP
  exact ⟨h_step_44909.trans aux_sym_5928.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end aux_sym_4249.AuxNs4096

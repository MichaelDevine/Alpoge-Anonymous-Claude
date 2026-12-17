import Proofs.Matrix.MatrixIdealLocalRing10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix X
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)

theorem aux_lem_8529 {p : ℕ} {e : Loc p} {b h h'} (s : e.AuxNs4741 h h') (N : ℕ) : e.AuxNs4741 (e.aux_sym_6220 b N h) (e.aux_sym_6220 b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, mem_of_ring_hom_subring_lem e.σ.toRingHom aux_sym_105 (fun a h => (e.ringHomDef_149 ⟨a, h⟩).2) m, by rw [Loc.aux_sym_6220, Loc.aux_sym_6220, q, Matrix.map_mul, mul_assoc]⟩
theorem aux_lem_11046 {p : ℕ} {e : Loc p} {h h' h''} (s : e.AuxNs4741 h h') (t : e.AuxNs4741 h' h'') : e.AuxNs4741 h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem aux_sym_886 (k : aux_sym_9184 AuxStruct224) (psi : auxDef_8735) (aux_sym_4391 : auxDef_721) (aux_sym_8474 : auxDef_7544) (aux_sym_847 : auxDef_996) (aux_sym_2177 : ringHomDef_156) (aux_sym_400 : auxDef_8688) (tow : auxDef_1890) (aux_sym_5076 : auxDef_3591) (aux_sym_8472 : auxDef_5913)
    (aux_sym_10338 : auxDef_11859) (aux_sym_616 : auxDef_13654) (aux_sym_1219 : auxDef_7501) : auxDef_4256 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := aux_sym_1219 D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.aux_decl_400 (aux_sym_9184.aux_decl_400 psi ((aux_sym_7206 aux_sym_4391).aux_decl_400 ((aux_sym_7206 aux_sym_8474).aux_decl_400 (aux_sym_9184.aux_decl_400 aux_sym_847 (aux_sym_9184.aux_decl_400 aux_sym_2177 (aux_sym_9184.aux_decl_400 aux_sym_400 (aux_sym_9184.aux_decl_400 tow (aux_sym_9184.aux_decl_400 aux_sym_5076
    (aux_sym_9184.aux_decl_400 aux_sym_8472 (aux_sym_9184.aux_decl_400 aux_sym_10338 aux_sym_616))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, aux_sym_8474⟩, aux_sym_847, aux_sym_2177, aux_sym_400, tow, aux_sym_5076, aux_sym_8472, aux_sym_10338, aux_sym_616⟩ := v p e t (by omega)
  have aux_sym_4960 : ∀ {P Q : aux_sym_3628 e}, aux_sym_7106 P Q → aux_sym_7106 Q P := fun n => (aux_sym_847.1 _ _ n).1
  have tr : ∀ {P Q T : aux_sym_3628 e}, aux_sym_7106 P Q → aux_sym_7106 Q T → aux_sym_7106 P T := fun n m => (aux_sym_847.1 _ _ n).2.1 _ (.inl m)
  have aux_sym_10448 : ∀ {P Q : aux_sym_3628 e} {h b h' b'}, aux_sym_7954 P h b → aux_sym_7954 Q h' b' → aux_sym_7106 P Q → b = b' ∧ e.AuxNs4741 h h' := fun a b n =>
    ((aux_sym_847.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have aux_sym_9323 : ∀ {h h'}, e.AuxNs4741 h h' → e.AuxNs4741 h' h := fun ⟨_, m, q⟩ => ⟨_, (J.aux_sym_3884 m).1, by rw [q, mul_assoc, (J.aux_sym_8570 (aux_sym_7642 m)).1, mul_one]⟩
  refine ⟨aux_sym_8376 r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (aux_sym_8474 r ⊤ b).1 h' x
    have f : aux_sym_2504 P h b := ⟨1, one_mem _, aux_iff_lem_1697.2 (aux_lem_25459 (aux_sym_233 e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.aux_exists_lem_111 f
    obtain ⟨k', rfl, -⟩ := (J.aux_sym_3884 mk).2
    obtain ⟨U, U', V, aux_sym_10762, -⟩ := (aux_sym_8474 r ⊤ b).2.2 N h _ G G' ((aux_sym_8474 r ⊤ b).2.1 h G w (J.aux_mem_lem_1801 aux_sym_847 f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, aux_sym_10762⟩ P f).1
    obtain ⟨_, -, -, aux_sym_3042⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (aux_sym_847.2 _ _ _ m).1, (aux_sym_847.2 _ _ _ aux_sym_3042).1, ⟨_, aux_sym_3042⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', aux_sym_3042⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (aux_sym_10448 m m₁ n).1
    exact ⟨h'', aux_sym_3042, aux_lem_11046 (aux_lem_8529 s N) (aux_lem_11046 ⟨k, mk, rfl⟩ (aux_sym_10448 m₂ aux_sym_3042 n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have aux_sym_10535 := tr (tr (aux_sym_4960 n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have aux_sym_8738 := (aux_sym_10448 m₁ m₂ aux_sym_10535).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← aux_sym_8738] at w'
    have s₂ := aux_lem_11046 (aux_lem_11046 (aux_sym_9323 s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (aux_sym_400 Q₁ _ _).2 _ _ m₃ (aux_lem_11046 (aux_sym_9323 ⟨k, mk, rfl⟩) (aux_lem_8529 s₂ N)) (((aux_sym_400 _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, aux_sym_7858, sc⟩ := aux_sym_8472 r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st aux_sym_10535 n₃ (aux_sym_8738 ▸ st'.1) w' s₂ f₃
    exact tr ((aux_sym_847.1 _ _ (tr (aux_sym_4960 n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (aux_sym_5076 r ok N 𝔠 𝔟 _ _ (e1.trans aux_sym_8738) e2 aux_sym_7858 sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, aux_sym_3042⟩, s, st⟩
    exact ⟨𝔞, _, _, (aux_sym_847.1 _ _ n).2.2.1 η m, (aux_sym_847.1 _ _ n').2.2.1 η m, ((aux_sym_847.2 _ _ _ aux_sym_3042).2.2.1 η m).imp fun _ h => h.1, s,
      (aux_sym_10338 r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, aux_sym_3042⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, aux_sym_6682⟩ := (aux_sym_10338 r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (aux_sym_847.1 _ _ n).2.2.2.1 g, (aux_sym_847.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (aux_sym_847.2 _ _ _ aux_sym_3042).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, aux_sym_6682⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, aux_sym_3042⟩, ⟨k, mk, s⟩, st⟩ cp aux_sym_8218
    have aux_sym_4629 := aux_sym_2177 1
    simp only [pow_one] at aux_sym_4629
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (aux_sym_4629 P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (aux_sym_4629 Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, aux_sym_6682⟩ := aux_sym_616 r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((aux_sym_4629 P).2 _ cp).1 _ _ c₁).2.2 n, (((aux_sym_4629 Q₁).2 _ c₂).1 _ _ aux_sym_8218).2.2 n', ⟨_, e1 ▸ ((aux_sym_4629 Q).2 _ aux_sym_8218).2.2.2.2 _ _ aux_sym_3042⟩,
      ⟨k.map e.σ, mem_of_ring_hom_subring_lem e.σ.toRingHom aux_sym_105 (fun a h => (e.ringHomDef_149 ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, aux_sym_6682⟩
  obtain ⟨U, U', ev, aux_sym_6025, g, ⟨a1, a2, a3, -, aux_sym_6438⟩, ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -, aux_sym_9087⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, aux_sym_6025, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, aux_sym_6438⟩, ⟨aux_sym_8407, aux_sym_6691, fun i => (aux_sym_5404 i).trans le, lt, aux_sym_9087⟩, z⟩

end aux_sym_6671.aux_sym_4504.aux_sym_6424

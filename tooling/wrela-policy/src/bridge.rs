//! Zero-cost structural conversions between `wrela_spec` types and zero-dependency
//! Tier 0A `wrela_admit` types.

use wrela_admit::cas as admit_cas;
use wrela_admit::sha256 as admit_sha;

#[inline]
pub const fn to_admit_digest(d: wrela_spec::Digest) -> admit_sha::Digest {
    admit_sha::Digest::from_bytes(*d.as_bytes())
}

#[inline]
pub const fn to_spec_digest(d: admit_sha::Digest) -> wrela_spec::Digest {
    wrela_spec::Digest::from_bytes(*d.as_bytes())
}

#[inline]
pub const fn to_admit_behavior_id(b: wrela_spec::BehaviorId) -> admit_sha::BehaviorId {
    admit_sha::BehaviorId::new(to_admit_digest(b.digest()))
}

#[inline]
pub const fn to_spec_behavior_id(b: admit_sha::BehaviorId) -> wrela_spec::BehaviorId {
    wrela_spec::BehaviorId::new(to_spec_digest(b.digest()))
}

#[inline]
pub const fn to_admit_deploy_id(d: wrela_spec::DeployId) -> admit_sha::DeployId {
    admit_sha::DeployId::new(to_admit_digest(d.digest()))
}

#[inline]
pub const fn to_spec_deploy_id(d: admit_sha::DeployId) -> wrela_spec::DeployId {
    wrela_spec::DeployId::new(to_spec_digest(d.digest()))
}

#[inline]
pub const fn to_admit_cost_vec(c: wrela_spec::CostVec) -> admit_cas::CostVec {
    admit_cas::CostVec {
        alu: c.alu,
        mem: c.mem,
        branch: c.branch,
        mul_div: c.mul_div,
    }
}

#[inline]
pub const fn to_spec_cost_vec(c: admit_cas::CostVec) -> wrela_spec::CostVec {
    wrela_spec::CostVec {
        alu: c.alu,
        mem: c.mem,
        branch: c.branch,
        mul_div: c.mul_div,
    }
}

#[inline]
pub const fn to_admit_axis_bound(a: wrela_spec::AxisBound) -> admit_cas::AxisBound {
    admit_cas::AxisBound {
        lin_num: a.lin_num,
        lin_den: a.lin_den,
        log_mul: a.log_mul,
        quad_mul: a.quad_mul,
        const_val: a.const_val,
    }
}

#[inline]
pub const fn to_spec_axis_bound(a: admit_cas::AxisBound) -> wrela_spec::AxisBound {
    wrela_spec::AxisBound {
        lin_num: a.lin_num,
        lin_den: a.lin_den,
        log_mul: a.log_mul,
        quad_mul: a.quad_mul,
        const_val: a.const_val,
    }
}

#[inline]
pub const fn to_admit_cost_bound(c: wrela_spec::CostBound) -> admit_cas::CostBound {
    admit_cas::CostBound {
        alu: to_admit_axis_bound(c.alu),
        mem: to_admit_axis_bound(c.mem),
        branch: to_admit_axis_bound(c.branch),
        mul_div: to_admit_axis_bound(c.mul_div),
    }
}

#[inline]
pub const fn to_spec_cost_bound(c: admit_cas::CostBound) -> wrela_spec::CostBound {
    wrela_spec::CostBound {
        alu: to_spec_axis_bound(c.alu),
        mem: to_spec_axis_bound(c.mem),
        branch: to_spec_axis_bound(c.branch),
        mul_div: to_spec_axis_bound(c.mul_div),
    }
}

"""
OpenAI-compatible LLM provider registry.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Provider:
    """One OpenAI-compatible chat/completions endpoint.

    ``api_key_env`` is the environment variable consulted for the key when one
    is not passed explicitly. ``max_tokens`` caps the per-request completion
    length (providers reject the Anthropic-sized default).
    """

    name: str
    base_url: str
    api_key_env: str
    default_model: str
    max_tokens: int = 8192
    # Some relays/reasoning models drop long non-streaming requests upstream, so
    # callers that support it (e.g. GeoJudge) should stream token-by-token.
    stream: bool = False


PROVIDERS: dict[str, Provider] = {
    # DeepSeek's OpenAI-compatible API. Output is capped at 8192 tokens.
    "deepseek": Provider(
        name="deepseek",
        base_url="https://api.deepseek.com",
        api_key_env="DEEPSEEK_API_KEY",
        default_model="deepseek-v4-pro",
        # v4-pro is a reasoning model: max_tokens caps reasoning + answer
        # combined, so 8192 is eaten by chain-of-thought on hard prompts and the
        # answer comes back empty. Give it ample room (API ceiling is 131072).
        max_tokens=65536,
    ),
    # Xiaomi MiMo, served from the token-plan platform (OpenAI-compatible).
    "xiaomi": Provider(
        name="xiaomi",
        base_url="https://token-plan-cn.xiaomimimo.com/v1",
        api_key_env="XIAOMI_API_KEY",
        default_model="mimo-v2.5-pro",
        max_tokens=65536,
    ),
    # Alibaba Qwen via the official DashScope OpenAI-compatible endpoint
    # (sk-ws-* subscription key; the team Token Plan relay key does NOT work here).
    # Reasoning variants (qwen3-*-thinking) may need a larger max_tokens —
    # pass --model to pick one and bump the cap here if replies come back empty.
    "qwen": Provider(
        name="qwen",
        base_url="https://dashscope.aliyuncs.com/compatible-mode/v1",
        api_key_env="DASHSCOPE_API_KEY",
        default_model="qwen3.7-max",
        max_tokens=65536,
    ),
    # Zhipu GLM via the official BigModel open platform (OpenAI-compatible).
    # glm-5.2 is a reasoning model: max_tokens caps thinking + answer combined.
    "glm": Provider(
        name="glm",
        base_url="https://open.bigmodel.cn/api/paas/v4",
        api_key_env="ZHIPU_API_KEY",
        default_model="glm-5.2",
        max_tokens=65536,
    ),
    # MiniMax open platform, CN-mainland endpoint (international accounts use
    # api.minimax.io/v1 instead). M-series are reasoning models: max_tokens
    # caps thinking + answer combined, so give ample room like deepseek, and
    # replies take minutes — non-streaming requests hit the HTTP timeout
    # ("Request timed out"), so stream token-by-token.
    # Other ids: MiniMax-M2.7, MiniMax-M2.5(-highspeed), MiniMax-M2.1, MiniMax-M2.
    "minimax": Provider(
        name="minimax",
        base_url="https://api.minimaxi.com/v1",
        api_key_env="MINIMAX_API_KEY",
        default_model="MiniMax-M3",
        max_tokens=65536,
        stream=True,
    ),
    # GPT-5.5 via the relay used for LLM-as-judge scoring. Reasoning replies
    # exceed the relay's non-streaming timeout, so it MUST be streamed
    # (``stream=True``); GeoJudge honours that. Keyed by OPENAI_API_KEY.
    "gpt": Provider(
        name="gpt",
        base_url="http://relay-us1.virvm.com:47451/v1",
        api_key_env="OPENAI_API_KEY",
        default_model="gpt-5.5",
        max_tokens=65536,
        stream=True,
    ),
}


def get_provider(name: str) -> Provider | None:
    """Return the :class:`Provider` registered under ``name``, or ``None``."""
    return PROVIDERS.get(name)


def provider_names() -> list[str]:
    """Registered OpenAI-compatible provider names (for CLI ``choices``)."""
    return list(PROVIDERS)
